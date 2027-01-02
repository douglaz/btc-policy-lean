#define _GNU_SOURCE
#include <lean/lean.h>
#include <arpa/inet.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <linux/magic.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/ssl.h>
#include <openssl/x509.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <secp256k1.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/eventfd.h>
#include <sys/mman.h>
#include <sys/pidfd.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/vfs.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#define WIPE(data, size) explicit_bzero((data), (size))

static atomic_bool interruptible;
static atomic_bool interrupted;

static void note_interrupt(int number)
{
    (void)number;
    atomic_store_explicit(&interrupted, true, memory_order_relaxed);
}

LEAN_EXPORT uint8_t btc_policy_node_watch_interrupt(void)
{
    struct sigaction action = {0};
    action.sa_handler = note_interrupt;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGINT, &action, NULL) != 0 || sigaction(SIGTERM, &action, NULL) != 0)
        return 0;
    atomic_store(&interruptible, true);
    return 1;
}

LEAN_EXPORT uint8_t btc_policy_node_interrupted(void)
{
    return atomic_load(&interrupted);
}

LEAN_EXPORT uint8_t btc_policy_node_pairing_output(void)
{
    struct stat info;
    return fstat(STDOUT_FILENO, &info) == 0 &&
        (isatty(STDOUT_FILENO) || S_ISFIFO(info.st_mode) || S_ISSOCK(info.st_mode));
}

/* A caught signal may arrive on another runtime thread. Bound the blocking wait, then
   allow the caller to unwind its secret scopes. */
static ssize_t read_input(void *buffer)
{
    if (atomic_load(&interruptible)) {
        struct pollfd input = {STDIN_FILENO, POLLIN, 0};
        while (!atomic_load(&interrupted)) {
            int result = poll(&input, 1, 100);
            if (result > 0)
                break;
            if (result < 0 && errno != EINTR)
                return -1;
        }
        if (atomic_load(&interrupted)) {
            errno = ECANCELED;
            return -1;
        }
    }
    return read(STDIN_FILENO, buffer, 1);
}

/* One bounded, interruptible read of an operator-supplied file or pipe. The caller
   locks its setup mappings before reading and wipes the returned array. */
LEAN_EXPORT lean_obj_res btc_policy_node_read_setup_input(b_lean_obj_arg path, uint32_t limit)
{
    if (limit >= INT_MAX)
        return lean_box(0);
    const int fd = open(lean_string_cstr(path), O_RDONLY | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0)
        return lean_box(0);
    const size_t capacity = (size_t)limit + 1;
    lean_object *bytes = lean_alloc_sarray(1, 0, capacity);
    size_t length = 0;
    struct pollfd input = {fd, POLLIN, 0};
    while (!atomic_load(&interrupted)) {
        const int ready = poll(&input, 1, 100);
        if (ready < 0 && errno != EINTR)
            break;
        if (ready <= 0)
            continue;
        const ssize_t got = read(fd, lean_sarray_cptr(bytes) + length, capacity - length);
        if (got < 0) {
            if (errno == EINTR || errno == EAGAIN)
                continue;
            break;
        }
        length += (size_t)got;
        if (got == 0 || length == capacity) {
            close(fd);
            lean_to_sarray(bytes)->m_size = length;
            lean_object *some = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(some, 0, bytes);
            return some;
        }
    }
    close(fd);
    WIPE(lean_sarray_cptr(bytes), capacity);
    lean_dec(bytes);
    return lean_box(0);
}

/* The runtime refers to pthread_create and uv_read_start, so the code of each must not keep the rest of
   this file in a link. */
#define THREAD_START __attribute__((section(".text.thread_start")))
#define READ_START __attribute__((section(".text.read_start")))

/* The C library's own call, for a caller that handles a refusal itself. */
THREAD_START static int create_thread(pthread_t *thread, const pthread_attr_t *attr, void *(*run)(void *), void *arg)
{
    int (*create)(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
    *(void **)&create = dlsym(RTLD_NEXT, "pthread_create");
    return create == NULL ? EAGAIN : create(thread, attr, run, arg);
}

/* The Lean runtime calls this one, and it ends the process when a thread cannot start. A guardian
   starts only once, so a passing shortage of threads or memory is waited out for a minute. */
THREAD_START int pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*run)(void *), void *arg)
{
    const struct timespec pause = {0, 100000000};
    int error = create_thread(thread, attr, run, arg);
    for (int tries = 600; error == EAGAIN && tries > 0; --tries) {
        nanosleep(&pause, NULL);
        error = create_thread(thread, attr, run, arg);
    }
    return error;
}

/* The three types of libuv that uv_read_start needs, as its documentation gives them for Unix. */
typedef struct uv_stream_s uv_stream_t;
typedef struct { char *base; size_t len; } uv_buf_t;
typedef void (*uv_alloc_cb)(uv_stream_t *, size_t, uv_buf_t *);
typedef void (*uv_read_cb)(uv_stream_t *, ssize_t, const uv_buf_t *);

/* The runtime's own callback for a received chunk. The runtime holds its event loop lock over every
   call into libuv and every callback, so this has one writer or reader at a time. */
static uv_read_cb deliver_chunk;

/* The runtime moves a chunk that fills less than half of its buffer into a smaller one, and frees
   the first with the bytes still in it. A reference keeps that buffer until it is wiped. */
READ_START static void deliver_and_wipe(uv_stream_t *stream, ssize_t count, const uv_buf_t *buffer)
{
    lean_object *moved = NULL;
    char *bytes = buffer->base;
    if (count > 0 && (size_t)count < buffer->len - (size_t)count) {
        moved = (lean_object *)(bytes - offsetof(lean_sarray_object, m_data));
        lean_inc(moved);
    }
    deliver_chunk(stream, count, buffer);
    if (moved != NULL) {
        WIPE(bytes, (size_t)count);
        lean_dec(moved);
    }
}

/* The runtime calls this one for each receive. Its other caller waits for data without a buffer. */
READ_START int uv_read_start(uv_stream_t *stream, uv_alloc_cb alloc, uv_read_cb read)
{
    int (*start)(uv_stream_t *, uv_alloc_cb, uv_read_cb);
    uv_buf_t buffer = {NULL, 0};
    *(void **)&start = dlsym(RTLD_NEXT, "uv_read_start");
    if (start == NULL) return -ENOSYS;
    alloc(stream, 0, &buffer);
    if (buffer.len == 0) return start(stream, alloc, read);
    if (deliver_chunk != NULL && deliver_chunk != read) return -ENOSYS;
    deliver_chunk = read;
    return start(stream, alloc, deliver_and_wipe);
}

/* The operator starts alert hooks in their own session. The runtime can reap the process-group
 * leader at any moment, and its PID can then be reused. Only an unreaped child answers waitid, and
 * the descriptor names that process whatever happens to its PID. Without a descriptor, or on a
 * kernel before Linux 6.9, which cannot signal a group through one, the group is killed by PID right
 * after that answer: the watch waits for the hook, so a hook that nobody kills would hold it. ESRCH
 * says that nothing of the group is left, so its number is not used. */
LEAN_EXPORT lean_obj_res btc_policy_operator_kill_hook(uint32_t pid)
{
    if (pid > 1 && pid <= INT_MAX) {
        siginfo_t state;
        int leader = pidfd_open((pid_t)pid, 0);
        if (waitid(leader >= 0 ? P_PIDFD : P_PID, leader >= 0 ? (id_t)leader : pid, &state,
                   WEXITED | WNOHANG | WNOWAIT) == 0 &&
            (leader < 0 || (pidfd_send_signal(leader, SIGKILL, NULL, PIDFD_SIGNAL_PROCESS_GROUP) != 0 &&
                            errno != ESRCH)))
            kill(-(pid_t)pid, SIGKILL);
        if (leader >= 0)
            close(leader);
    }
    return lean_box(0);
}

/* The watch runs hooks directly. Close inherited descriptors at exec, while keeping
   the watch's own descriptors available for the rest of the poll. */
LEAN_EXPORT uint8_t btc_policy_operator_isolate_hook(void)
{
    return close_range(3, UINT_MAX, CLOSE_RANGE_CLOEXEC) == 0;
}

#ifdef NODE_SIGNATURE_STACK_TEST
#include <sys/random.h>
#endif

enum { SIGNATURE_STACK_SIZE = 64 * 1024 };

enum signature_status { SIGNATURE_VALID, SIGNATURE_BAD_DER, SIGNATURE_INVALID };

struct signature_job {
    secp256k1_context *signing_context;
    unsigned char key[33];
    unsigned char digest[32];
    unsigned char der[72];
    size_t length;
    enum signature_status status;
};

struct signature_stack {
    unsigned char *bytes;
    size_t page;
};

/* A guard page below the stack and a locked workspace above it. */
static bool signature_stack_open(struct signature_stack *stack)
{
    long page = sysconf(_SC_PAGESIZE);
    if (page < (long)sizeof(struct signature_job) || SIGNATURE_STACK_SIZE % (size_t)page != 0)
        return false;
    size_t usable = SIGNATURE_STACK_SIZE + (size_t)page;
    unsigned char *base = mmap(NULL, (size_t)page + usable, PROT_NONE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED)
        return false;
    unsigned char *bytes = base + page;
    if (mprotect(bytes, usable, PROT_READ | PROT_WRITE) != 0 || mlock(bytes, usable) != 0) {
        munmap(base, (size_t)page + usable);
        return false;
    }
    (void)madvise(bytes, usable, MADV_DONTDUMP);
    *stack = (struct signature_stack){bytes, (size_t)page};
    return true;
}

static void signature_stack_close(struct signature_stack stack)
{
    WIPE(stack.bytes + SIGNATURE_STACK_SIZE, stack.page);
    munmap(stack.bytes - stack.page, SIGNATURE_STACK_SIZE + 2 * stack.page);
}

static bool signature_stack_run(struct signature_stack stack, void *(*work)(void *), void *job)
{
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0)
        return false;
    sigset_t signals;
    sigfillset(&signals);
    pthread_t thread;
    bool started = pthread_attr_setstack(&attr, stack.bytes, SIGNATURE_STACK_SIZE) == 0 &&
        pthread_attr_setsigmask_np(&attr, &signals) == 0 &&
        create_thread(&thread, &attr, work, job) == 0;
    pthread_attr_destroy(&attr);
    if (started && pthread_join(thread, NULL) != 0)
        abort(); /* The worker could still own the mapping. */
    /* Join ends all use of the caller-supplied stack, including runtime frames. */
    WIPE(stack.bytes, SIGNATURE_STACK_SIZE);
    return started;
}

/* Keep the caller's stack out of transfers of signature and digest bytes. */
static void signature_copy(volatile unsigned char *out, const volatile unsigned char *in, size_t size)
{
    for (size_t i = 0; i < size; ++i)
        out[i] = in[i];
}

/* The result codes are interpreted by the owning Lean startup operation. */
#define RESULT(name, tag, value)                 \
    lean_object *name = lean_alloc_ctor(tag, 1, 0); \
    lean_ctor_set(name, 0, value)

struct node_key {
    unsigned char scalar[32];
    unsigned char message[33];
};

LEAN_EXPORT void btc_policy_node_key_destroy(void *data)
{
    WIPE(data, sizeof(struct node_key));
    munlock(data, sizeof(struct node_key));
    munmap(data, sizeof(struct node_key));
}

static void node_key_foreach(void *data, lean_object *visit)
{
    /* The locked payload holds bytes only and contains no Lean references. */
    (void)data;
    (void)visit;
}

static lean_external_class node_key_class = {btc_policy_node_key_destroy, node_key_foreach};

/* The low bits publish Lockdown, poison and wallet readiness with the heartbeat.
 * The remaining bits hold 1 + floor(wall seconds / 10), or zero before a tick.
 */
enum guard_flag { GUARD_LOCKED = 1, GUARD_POISONED = 2, GUARD_WALLET = 4 };
typedef _Atomic unsigned long long guard_cell;
_Static_assert(ATOMIC_LLONG_LOCK_FREE == 2, "guard atomics must be lock-free");
_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "link atomics must be lock-free");

/* Outbound descriptors from the start of a write until the link closes. A writer stores
 * its descriptor in a free slot and then reads the poison bit. Poison sets the bit and then
 * aborts every stored descriptor. All four accesses are sequentially consistent, so either
 * the writer sees the bit or the scan sees the descriptor. A scan counts itself in a slot
 * before reading it, and a writer clears the slot and waits for that count before closing,
 * so a scan never aborts a reused descriptor number.
 */
enum { GUARD_LINKS = 64 };

struct guard_link {
    _Atomic int fd;
    _Atomic unsigned scans;
};

/* The cell comes first, so the cell functions below read the guard as a guard_cell. */
struct guard {
    guard_cell cell;
    guard_cell history;
    struct guard_link links[GUARD_LINKS];
};

LEAN_EXPORT lean_obj_res btc_policy_node_guard_create(uint8_t locked, uint8_t poisoned)
{
    static lean_external_class cls = {free, node_key_foreach};
    struct guard *guard = malloc(sizeof(*guard));
    if (guard == NULL)
        abort();
    atomic_init(&guard->cell, (locked || poisoned ? GUARD_LOCKED : 0) | (poisoned ? GUARD_POISONED : 0));
    atomic_init(&guard->history, 0);
    for (size_t i = 0; i < GUARD_LINKS; ++i) {
        atomic_init(&guard->links[i].fd, -1);
        atomic_init(&guard->links[i].scans, 0);
    }
    return lean_alloc_external(&cls, guard);
}

/* Disconnects a TCP socket. The kernel drops its unsent queue and resets the peer, so no
 * byte it holds leaves after this returns. `shutdown` would send the queue before its FIN. */
static void link_abort(int fd)
{
    struct sockaddr unspec = {.sa_family = AF_UNSPEC};
    connect(fd, &unspec, sizeof(unspec));
}

/* Runs after poison is published. It takes no lock and waits on no peer. */
LEAN_EXPORT uint8_t btc_policy_node_guard_sever(b_lean_obj_arg state)
{
    struct guard *guard = lean_get_external_data(state);
    if ((atomic_load(&guard->cell) & GUARD_POISONED) == 0)
        return 0;
    for (size_t i = 0; i < GUARD_LINKS; ++i) {
        struct guard_link *slot = &guard->links[i];
        atomic_fetch_add(&slot->scans, 1);
        int fd = atomic_load(&slot->fd);
        if (fd >= 0)
            link_abort(fd);
        atomic_fetch_sub(&slot->scans, 1);
    }
    return 1;
}

/* What a TLS handshake proved about the other end. A member is TLS_MEMBER plus its node id. */
enum { TLS_ANONYMOUS = 1, TLS_COORDINATOR = 2, TLS_PINNED = 3, TLS_MEMBER = 4 };
enum { TLS_BINDING_CERT_BYTES = 324 };

/* A native connection. Each exchange has one deadline. An outbound link belongs to a poison
 * guard. An inbound one has none and never enters the guard's table. Without `ssl` the link is
 * plaintext loopback. */
struct link {
    lean_object *guard;
    int fd;
    int slot;
    uint64_t deadline;
    uint64_t arrived;
    lean_object *header;
    lean_object *payload;
    size_t sent;
    bool begun;
    SSL *ssl;
    lean_object *tls;
    uint32_t expect;
    uint32_t peer;
    char source[INET6_ADDRSTRLEN];
    size_t certificate_size;
    unsigned char presented[96];
    size_t presented_size;
    unsigned char pin[32];
};

static uint64_t monotonic_ms(void)
{
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (uint64_t)now.tv_sec * 1000 + (uint64_t)now.tv_nsec / 1000000;
}

static uint64_t deadline_after(uint64_t now, uint64_t millis)
{
    return now + (millis < UINT64_MAX - now ? millis : UINT64_MAX - now);
}

static bool link_poisoned(const struct link *link)
{
    if (link->guard == NULL)
        return false;
    const struct guard *guard = lean_get_external_data(link->guard);
    return (atomic_load(&guard->cell) & GUARD_POISONED) != 0;
}

static bool link_wait(const struct link *link, short events)
{
    struct pollfd watch = {link->fd, events, 0};
    for (;;) {
        uint64_t now = monotonic_ms();
        if (now >= link->deadline || link_poisoned(link) || atomic_load(&interrupted))
            return false;
        uint64_t left = link->deadline - now;
        const bool cancellable = atomic_load(&interruptible);
        if (cancellable && left > 100)
            left = 100;
        int ready = poll(&watch, 1, left > INT_MAX ? INT_MAX : (int)left);
        if (ready > 0)
            return true;
        if (!(ready == 0 ? cancellable : errno == EINTR))
            return false;
    }
}

/* Stores the descriptor in a free slot of the guard's table. */
static bool link_register(struct link *link, struct guard *guard)
{
    for (int i = 0; i < GUARD_LINKS && link->slot < 0; ++i) {
        int empty = -1;
        if (atomic_compare_exchange_strong(&guard->links[i].fd, &empty, link->fd))
            link->slot = i;
    }
    return link->slot >= 0;
}

static void link_unregister(struct link *link)
{
    if (link->slot < 0)
        return;
    struct guard *guard = lean_get_external_data(link->guard);
    struct guard_link *slot = &guard->links[link->slot];
    atomic_store(&slot->fd, -1);
    while (atomic_load(&slot->scans) != 0)
        sched_yield();
    link->slot = -1;
}

/* A registered link carried a write. Its queue goes before it leaves the table. */
static void link_release(struct link *link)
{
    if (link->slot >= 0)
        link_abort(link->fd);
    link_unregister(link);
    if (link->fd >= 0)
        close(link->fd);
    link->fd = -1;
    if (link->header != NULL)
        lean_dec(link->header);
    if (link->payload != NULL)
        lean_dec(link->payload);
    link->header = link->payload = NULL;
    if (link->ssl != NULL)
        SSL_free(link->ssl);
    link->ssl = NULL;
    if (link->tls != NULL)
        lean_dec(link->tls);
    link->tls = NULL;
}

static void link_destroy(void *data)
{
    struct link *link = data;
    link_release(link);
    if (link->guard != NULL)
        lean_dec(link->guard);
    free(link);
}

static lean_external_class link_class = {link_destroy, node_key_foreach};

static int tls_error(const struct link *link, int result)
{
    int why = SSL_get_error(link->ssl, result);
    ERR_clear_error();
    return why;
}

/* A TLS call that could not finish: true once the socket is ready for another try. */
static bool tls_retry(const struct link *link, int why, bool wait)
{
    if (why == SSL_ERROR_WANT_READ)
        return wait && link_wait(link, POLLIN);
    return why == SSL_ERROR_WANT_WRITE && wait && link_wait(link, POLLOUT);
}

static bool wire_ready(const struct link *link);

/* Writes what the socket accepts. With `wait`, polls until done or the deadline. */
static bool link_send(struct link *link, bool wait)
{
    size_t head = lean_sarray_size(link->header);
    size_t body = lean_sarray_size(link->payload);
    while (link->ssl != NULL && link->sent < head + body) {
        bool first = link->sent < head;
        const unsigned char *from = first ? lean_sarray_cptr(link->header) + link->sent
                                          : lean_sarray_cptr(link->payload) + (link->sent - head);
        size_t left = first ? head - link->sent : head + body - link->sent;
        ERR_clear_error();
        int written = SSL_write(link->ssl, from, left > INT_MAX ? INT_MAX : (int)left);
        if (written > 0)
            link->sent += (size_t)written;
        else if (!tls_retry(link, tls_error(link, written), wait))
            return false;
    }
    while (link->sent < head + body) {
        if (!wire_ready(link))
            return false;
        struct iovec parts[2];
        size_t count = 0;
        if (link->sent < head)
            parts[count++] = (struct iovec){lean_sarray_cptr(link->header) + link->sent, head - link->sent};
        size_t offset = link->sent < head ? 0 : link->sent - head;
        parts[count++] = (struct iovec){lean_sarray_cptr(link->payload) + offset, body - offset};
        struct msghdr message = {.msg_iov = parts, .msg_iovlen = count};
        ssize_t written = sendmsg(link->fd, &message, MSG_NOSIGNAL | MSG_DONTWAIT);
        if (written > 0)
            link->sent += (size_t)written;
        else if (written == 0 || (errno != EINTR &&
                 !((errno == EAGAIN || errno == EWOULDBLOCK) && wait && link_wait(link, POLLOUT))))
            return false;
    }
    return true;
}

LEAN_EXPORT lean_obj_res btc_policy_node_link_open(b_lean_obj_arg state, uint16_t port, uint64_t millis)
{
    int fd = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    if (fd < 0)
        return lean_box(0);
    struct link *link = malloc(sizeof(*link));
    if (link == NULL)
        abort();
    uint64_t now = monotonic_ms();
    *link = (struct link){.guard = state, .fd = fd, .slot = -1, .deadline = deadline_after(now, millis)};
    lean_inc(state);
    lean_object *handle = lean_alloc_external(&link_class, link);
    struct sockaddr_in address = {.sin_family = AF_INET, .sin_port = htons(port),
                                  .sin_addr = {htonl(INADDR_LOOPBACK)}};
    bool connected = connect(fd, (struct sockaddr *)&address, sizeof(address)) == 0;
    if (!connected && errno == EINPROGRESS && link_wait(link, POLLOUT)) {
        int error = 0;
        socklen_t size = sizeof(error);
        connected = getsockopt(fd, SOL_SOCKET, SO_ERROR, &error, &size) == 0 && error == 0;
    }
    if (!connected) {
        lean_dec(handle);
        return lean_box(0);
    }
    RESULT(some, 1, handle);
    return some;
}

/* Register before checking poison so a later publication aborts the socket. An Escape
 * export continues on the still registered descriptor after its session reply. */
LEAN_EXPORT uint8_t btc_policy_node_link_begin(b_lean_obj_arg handle, b_lean_obj_arg header,
                                               b_lean_obj_arg payload, uint64_t next_millis)
{
    struct link *link = lean_get_external_data(handle);
    uint64_t now = monotonic_ms();
    if (link->fd < 0 || link->guard == NULL || link->header != NULL ||
        link->begun != (next_millis != 0) || (next_millis == 0 && now >= link->deadline))
        return 0;
    struct guard *guard = lean_get_external_data(link->guard);
    bool registered = link->slot >= 0;
    if (!link_register(link, guard))
        return 0;
    if ((atomic_load(&guard->cell) & GUARD_POISONED) != 0 || atomic_load(&interrupted)) {
        if (!registered)
            link_unregister(link);
        return 0;
    }
    link->begun = true;
    if (next_millis != 0)
        link->deadline = deadline_after(now, next_millis);
    lean_inc(header);
    lean_inc(payload);
    link->header = header;
    link->payload = payload;
    link->sent = 0;
    link_send(link, false);
    return 1;
}

/* Finishes the write outside the caller's locks. The link stays registered until it closes,
 * so poison still aborts it while its bytes wait in the kernel or it waits for the reply. */
LEAN_EXPORT uint8_t btc_policy_node_link_finish(b_lean_obj_arg handle)
{
    struct link *link = lean_get_external_data(handle);
    if (link->header == NULL)
        return 0;
    bool sent = link_send(link, true);
    lean_dec(link->header);
    lean_dec(link->payload);
    link->header = link->payload = NULL;
    return sent;
}

static ssize_t link_read_into(struct link *link, unsigned char *bytes, uint32_t count)
{
    while (link->fd >= 0 && link->ssl != NULL) {
        ERR_clear_error();
        int got = SSL_read(link->ssl, bytes, count > INT_MAX ? INT_MAX : (int)count);
        int why = got > 0 ? SSL_ERROR_NONE : tls_error(link, got);
        if (got > 0 || why == SSL_ERROR_ZERO_RETURN)
            return got > 0 ? got : 0;
        if (!tls_retry(link, why, true))
            break;
    }
    while (link->fd >= 0 && link->ssl == NULL && link_wait(link, POLLIN)) {
        ssize_t got = recv(link->fd, bytes, count, MSG_DONTWAIT);
        if (got >= 0)
            return got;
        if (errno != EINTR && errno != EAGAIN && errno != EWOULDBLOCK)
            break;
    }
    return -1;
}

LEAN_EXPORT lean_obj_res btc_policy_node_link_recv(b_lean_obj_arg handle, uint32_t count)
{
    lean_object *bytes = lean_alloc_sarray(1, 0, count);
    ssize_t got = link_read_into(lean_get_external_data(handle), lean_sarray_cptr(bytes), count);
    if (got < 0) {
        lean_dec(bytes);
        return lean_box(0);
    }
    lean_to_sarray(bytes)->m_size = (size_t)got;
    RESULT(some, 1, bytes);
    return some;
}

LEAN_EXPORT uint8_t btc_policy_node_link_deadline_passed(b_lean_obj_arg handle)
{
    const struct link *link = lean_get_external_data(handle);
    return monotonic_ms() >= link->deadline;
}

LEAN_EXPORT lean_obj_res btc_policy_node_link_close(b_lean_obj_arg handle)
{
    link_release(lean_get_external_data(handle));
    return lean_box(0);
}

LEAN_EXPORT uint64_t btc_policy_node_guard_read(b_lean_obj_arg state, uint8_t history)
{
    struct guard *guard = lean_get_external_data(state);
    return atomic_load(history ? &guard->history : &guard->cell);
}

LEAN_EXPORT uint8_t btc_policy_node_guard_close(b_lean_obj_arg state, uint8_t poisoned)
{
    guard_cell *cell = lean_get_external_data(state);
    unsigned flags = GUARD_LOCKED | (poisoned ? GUARD_POISONED : 0);
    return (atomic_fetch_or(cell, flags) & GUARD_LOCKED) == 0;
}

LEAN_EXPORT uint8_t btc_policy_node_guard_heartbeat(b_lean_obj_arg state, uint64_t wall)
{
    guard_cell *cell = lean_get_external_data(state);
    unsigned long long next_tick = (wall / 10 + 1) << 3;
    unsigned long long prior = atomic_load(cell);
    do {
        if ((prior & GUARD_POISONED) != 0 || (prior & ~7ULL) >= next_tick)
            return 0;
    } while (!atomic_compare_exchange_weak(cell, &prior, next_tick | (prior & 7ULL)));
    return 1;
}

LEAN_EXPORT uint8_t btc_policy_node_guard_compare(b_lean_obj_arg state, uint8_t history, uint64_t expected, uint64_t next)
{
    struct guard *guard = lean_get_external_data(state);
    guard_cell *cell = history ? &guard->history : &guard->cell;
    unsigned long long prior = expected;
    return atomic_compare_exchange_strong(cell, &prior, next);
}

LEAN_EXPORT uint8_t btc_policy_node_guard_wallet(b_lean_obj_arg state, uint8_t serving)
{
    guard_cell *cell = lean_get_external_data(state);
    if (serving)
        atomic_fetch_or(cell, GUARD_WALLET);
    else
        atomic_fetch_and(cell, ~(unsigned long long)GUARD_WALLET);
    return 1;
}

/* The count of an array that the program was built with is 0. Each later use of it would read the
   zeros of a wipe, in every thread, so nothing is written there. The first one is reported, and no
   suite accepts that line from a node. It is inlined because a call out of the wipe's own section would
   keep all of this file in every program that links the wipe. */
__attribute__((always_inline)) static inline bool program_constant(b_lean_obj_arg bytes)
{
    static atomic_flag reported = ATOMIC_FLAG_INIT;
    if (!lean_is_persistent(bytes) || lean_sarray_size(bytes) == 0)
        return false;
    if (!atomic_flag_test_and_set(&reported))
        fputs("a wipe reached a constant of the program\n", stderr);
    return true;
}

/* Lean counts the holders of an object upwards, and downwards once threads share it. A second holder
   of the scalar would read zeros for a secret, so the key is refused and the bytes are wiped still.
   A constant is refused as it is. */
LEAN_EXPORT lean_obj_res btc_policy_node_key_load(b_lean_obj_arg source)
{
    if (program_constant(source)) {
        RESULT(constant, 0, lean_box(2));
        return constant;
    }
    int holders = atomic_load_explicit(lean_get_rc_mt_addr(source), memory_order_relaxed);
    bool sole = holders == 1 || holders == -1;
    size_t size = lean_sarray_size(source);
    unsigned char *scalar = lean_sarray_cptr(source);
    unsigned status = sole ? 1 : 2;
    if (sole && size == sizeof(((struct node_key *)0)->scalar)) {
        struct node_key *key = mmap(NULL, sizeof(*key), PROT_READ | PROT_WRITE,
                                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        status = 2;
        if (key != MAP_FAILED) {
            if (mlock(key, sizeof(*key)) == 0) {
                (void)madvise(key, sizeof(*key), MADV_DONTDUMP);
                memcpy(key->scalar, scalar, size);
                WIPE(scalar, size);
                if (secp256k1_ec_seckey_verify(secp256k1_context_static, key->scalar)) {
                    RESULT(ok, 1, lean_alloc_external(&node_key_class, key));
                    return ok;
                }
                btc_policy_node_key_destroy(key);
                status = 1;
            } else {
                munmap(key, sizeof(*key));
            }
        }
    }
    WIPE(scalar, size);
    RESULT(error, 0, lean_box(status));
    return error;
}

LEAN_EXPORT lean_obj_res btc_policy_node_key_channel(b_lean_obj_arg handle)
{
    const struct node_key *signing = lean_get_external_data(handle);
    struct node_key *key = mmap(NULL, sizeof(*key), PROT_READ | PROT_WRITE,
                                MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (key == MAP_FAILED)
        return lean_box(0);
    if (mlock(key, sizeof(*key)) != 0) {
        munmap(key, sizeof(*key));
        return lean_box(0);
    }

    (void)madvise(key, sizeof(*key), MADV_DONTDUMP);
    static const unsigned char tag[] = "btc-policy/channel-key/v0";
    memcpy(key->message, signing->scalar, sizeof(signing->scalar));
    size_t length = sizeof(signing->scalar);
    for (unsigned attempt = 0; attempt <= 256; ++attempt) {
        if (attempt != 0) {
            key->message[32] = (unsigned char)(attempt - 1);
            length = sizeof(key->message);
        }
        if (!secp256k1_tagged_sha256(secp256k1_context_static, key->scalar, tag,
                                     sizeof(tag) - 1, key->message, length))
            break;
        if (secp256k1_ec_seckey_verify(secp256k1_context_static, key->scalar)) {
            WIPE(key->message, sizeof(key->message));
            RESULT(some, 1, lean_alloc_external(&node_key_class, key));
            return some;
        }
    }
    btc_policy_node_key_destroy(key);
    return lean_box(0);
}

/* MAN-21: a guardian's two PIN slots, each a salt, a verifier and a role mask, held in one
 * locked allocation. The finalizer wipes it, a call wipes it at shutdown, and an exit handler
 * wipes every live store, so no slot outlives the process's own exit path.
 */
enum { SLOT_SALT = 16, SLOT_VERIFIER = 32 };

struct pin_slot {
    unsigned char salt[SLOT_SALT];
    unsigned char verifier[SLOT_VERIFIER];
    unsigned char mask;
    unsigned char filled;
};

struct pin_slots {
    struct pin_slot slot[2];
    struct pin_slots *next;
    struct pin_slots **back;
};

/* The exit and explicit wipe paths can run while a request still holds a Lean reference. */
static pthread_mutex_t pin_slots_lock = PTHREAD_MUTEX_INITIALIZER;
static struct pin_slots *pin_slots_live;
static bool pin_slots_hooked;

static void pin_slots_wipe_all(void)
{
    pthread_mutex_lock(&pin_slots_lock);
    for (struct pin_slots *slots = pin_slots_live; slots != NULL; slots = slots->next)
        WIPE(slots->slot, sizeof(slots->slot));
    pthread_mutex_unlock(&pin_slots_lock);
}

static void pin_slots_destroy(void *data)
{
    struct pin_slots *slots = data;
    pthread_mutex_lock(&pin_slots_lock);
    *slots->back = slots->next;
    if (slots->next != NULL)
        slots->next->back = slots->back;
    pthread_mutex_unlock(&pin_slots_lock);
    WIPE(slots, sizeof(*slots));
    munlock(slots, sizeof(*slots));
    munmap(slots, sizeof(*slots));
}

static lean_external_class pin_slots_class = {pin_slots_destroy, node_key_foreach};

LEAN_EXPORT lean_obj_res btc_policy_node_slots_create(void)
{
    struct pin_slots *slots = mmap(NULL, sizeof(*slots), PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (slots == MAP_FAILED)
        return lean_box(0);
    if (madvise(slots, sizeof(*slots), MADV_DONTDUMP) != 0) {
        munmap(slots, sizeof(*slots));
        return lean_box(0);
    }
    if (mlock(slots, sizeof(*slots)) != 0) {
        munmap(slots, sizeof(*slots));
        return lean_box(0);
    }
    pthread_mutex_lock(&pin_slots_lock);
    bool hooked = pin_slots_hooked || atexit(pin_slots_wipe_all) == 0;
    if (hooked) {
        pin_slots_hooked = true;
        slots->next = pin_slots_live;
        slots->back = &pin_slots_live;
        if (pin_slots_live != NULL)
            pin_slots_live->back = &slots->next;
        pin_slots_live = slots;
    }
    pthread_mutex_unlock(&pin_slots_lock);
    if (!hooked) {
        munlock(slots, sizeof(*slots));
        munmap(slots, sizeof(*slots));
        return lean_box(0);
    }
    RESULT(some, 1, lean_alloc_external(&pin_slots_class, slots));
    return some;
}

static struct pin_slot *pin_slot_at(b_lean_obj_arg store, uint8_t index)
{
    struct pin_slots *slots = lean_get_external_data(store);
    return index < 2 ? &slots->slot[index] : NULL;
}

/* Copies a 16-byte salt and a 32-byte verifier into an empty slot. The caller wipes its copies. */
LEAN_EXPORT uint8_t btc_policy_node_slots_put(b_lean_obj_arg store, uint8_t index, b_lean_obj_arg salt,
                                              b_lean_obj_arg verifier, uint8_t mask)
{
    struct pin_slot *slot = pin_slot_at(store, index);
    if (slot == NULL || lean_sarray_size(salt) != SLOT_SALT ||
        lean_sarray_size(verifier) != SLOT_VERIFIER)
        return 0;
    pthread_mutex_lock(&pin_slots_lock);
    if (slot->filled) {
        pthread_mutex_unlock(&pin_slots_lock);
        return 0;
    }
    memcpy(slot->salt, lean_sarray_cptr(salt), SLOT_SALT);
    memcpy(slot->verifier, lean_sarray_cptr(verifier), SLOT_VERIFIER);
    slot->mask = mask;
    slot->filled = 1;
    pthread_mutex_unlock(&pin_slots_lock);
    return 1;
}

/* A new array holding the slot's salt, which the caller wipes. Empty for an empty slot. */
LEAN_EXPORT lean_obj_res btc_policy_node_slots_salt(b_lean_obj_arg store, uint8_t index)
{
    const struct pin_slot *slot = pin_slot_at(store, index);
    if (slot == NULL)
        return lean_alloc_sarray(1, 0, 0);
    lean_object *bytes = lean_alloc_sarray(1, SLOT_SALT, SLOT_SALT);
    pthread_mutex_lock(&pin_slots_lock);
    bool filled = slot->filled;
    if (filled)
        memcpy(lean_sarray_cptr(bytes), slot->salt, SLOT_SALT);
    pthread_mutex_unlock(&pin_slots_lock);
    if (filled)
        return bytes;
    lean_dec(bytes);
    return lean_alloc_sarray(1, 0, 0);
}

/* 0xff when `digest` is the slot's verifier, otherwise 0, folded over every byte. */
static uint8_t pin_slot_equal(const struct pin_slot *slot, b_lean_obj_arg digest)
{
    if (slot == NULL || lean_sarray_size(digest) != SLOT_VERIFIER)
        return 0;
    const unsigned char *bytes = lean_sarray_cptr(digest);
    volatile unsigned char difference = slot->filled ^ 1;
    for (size_t i = 0; i < SLOT_VERIFIER; ++i)
        difference |= bytes[i] ^ slot->verifier[i];
    return (uint8_t)(((unsigned)difference - 1) >> 8);
}

/* Read the match mask and unmasked role together, so a wipe cannot split the result. */
LEAN_EXPORT uint16_t btc_policy_node_slots_read(b_lean_obj_arg store, uint8_t index,
                                               b_lean_obj_arg verifier, b_lean_obj_arg role_digest)
{
    const struct pin_slot *slot = pin_slot_at(store, index);
    if (slot == NULL || lean_sarray_size(role_digest) != SLOT_VERIFIER)
        return 0;
    pthread_mutex_lock(&pin_slots_lock);
    uint8_t matched = pin_slot_equal(slot, verifier);
    uint8_t role = lean_sarray_cptr(role_digest)[0] ^ slot->mask;
    pthread_mutex_unlock(&pin_slots_lock);
    return ((uint16_t)matched << 8) | role;
}

/* Whether `bytes` repeats either verifier. Both are compared. */
LEAN_EXPORT uint8_t btc_policy_node_slots_holds(b_lean_obj_arg store, b_lean_obj_arg bytes)
{
    pthread_mutex_lock(&pin_slots_lock);
    uint8_t matched = pin_slot_equal(pin_slot_at(store, 0), bytes) | pin_slot_equal(pin_slot_at(store, 1), bytes);
    pthread_mutex_unlock(&pin_slots_lock);
    return matched != 0;
}

/* Empties both slots now. The store stays locked until its finalizer runs. */
LEAN_EXPORT lean_obj_res btc_policy_node_slots_wipe(b_lean_obj_arg store)
{
    struct pin_slots *slots = lean_get_external_data(store);
    pthread_mutex_lock(&pin_slots_lock);
    WIPE(slots->slot, sizeof(slots->slot));
    pthread_mutex_unlock(&pin_slots_lock);
    return lean_box(0);
}

/* Keep this definition visible to the executable's symbol check. */
__attribute__((retain)) LEAN_EXPORT lean_obj_res btc_policy_node_wipe_bytes(b_lean_obj_arg bytes)
{
    if (program_constant(bytes))
        return lean_box(0);
    volatile unsigned char *data = lean_sarray_cptr(bytes);
    for (size_t i = 0; i < lean_sarray_size(bytes); ++i)
        data[i] = 0;
    return lean_box(0);
}

static bool random_bytes(unsigned char *data, size_t size)
{
    size_t offset = 0;
    while (offset < size) {
        ssize_t count = syscall(SYS_getrandom, data + offset, size - offset, 0);
        if (count < 0 && errno == EINTR)
            continue;
        if (count <= 0)
            return false;
        offset += (size_t)count;
    }
    return true;
}

LEAN_EXPORT lean_obj_res btc_policy_node_random_bytes(uint32_t size)
{
    lean_object *bytes = lean_alloc_sarray(1, size, size);
    unsigned char *data = lean_sarray_cptr(bytes);
    if (!random_bytes(data, size)) {
        WIPE(data, size);
        lean_dec(bytes);
        return lean_box(0);
    }
    RESULT(some, 1, bytes);
    return some;
}

LEAN_EXPORT lean_obj_res btc_policy_node_key_generate(void)
{
    struct node_key *key = mmap(NULL, sizeof(*key), PROT_READ | PROT_WRITE,
                                MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (key == MAP_FAILED)
        return lean_box(0);
    if (mlock(key, sizeof(*key)) != 0) {
        munmap(key, sizeof(*key));
        return lean_box(0);
    }
    (void)madvise(key, sizeof(*key), MADV_DONTDUMP);
    for (unsigned attempt = 0; attempt < 64; ++attempt) {
        if (!random_bytes(key->scalar, sizeof key->scalar))
            break;
        if (secp256k1_ec_seckey_verify(secp256k1_context_static, key->scalar)) {
            RESULT(some, 1, lean_alloc_external(&node_key_class, key));
            return some;
        }
    }
    btc_policy_node_key_destroy(key);
    return lean_box(0);
}

static void *tweak_on_stack(void *arg)
{
    struct signature_job *job = arg;
    job->status = secp256k1_ec_seckey_tweak_add(secp256k1_context_static, job->key, job->digest)
        ? SIGNATURE_VALID : SIGNATURE_INVALID;
    return NULL;
}

/* MAN-16: one step of BIP-32's private child derivation. The child key takes the place of the key
   it comes from, in the same locked memory, so nothing holds the earlier key once this returns. A
   tweak of the group order or more, or a child key of zero, leaves the memory zero. */
LEAN_EXPORT uint8_t btc_policy_node_key_advance(b_lean_obj_arg handle, b_lean_obj_arg tweak)
{
    struct node_key *key = lean_get_external_data(handle);
    struct signature_stack stack;
    bool derived = false;
    if (lean_sarray_size(tweak) == 32 && signature_stack_open(&stack)) {
        struct signature_job *job = (void *)(stack.bytes + SIGNATURE_STACK_SIZE);
        job->status = SIGNATURE_INVALID;
        signature_copy(job->key, key->scalar, sizeof(key->scalar));
        signature_copy(job->digest, lean_sarray_cptr(tweak), sizeof(job->digest));
        derived = signature_stack_run(stack, tweak_on_stack, job) && job->status == SIGNATURE_VALID;
        if (derived)
            signature_copy(key->scalar, job->key, sizeof(key->scalar));
        signature_stack_close(stack);
    }
    if (!derived)
        WIPE(key, sizeof(*key));
    return derived;
}

static secp256k1_context *blinded_context(void)
{
    lean_object *random = btc_policy_node_random_bytes(32);
    if (lean_is_scalar(random))
        return NULL;
    lean_object *seed = lean_ctor_get(random, 0);
    secp256k1_context *context = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    bool blinded = secp256k1_context_randomize(context, lean_sarray_cptr(seed)) != 0;
    WIPE(lean_sarray_cptr(seed), lean_sarray_size(seed));
    lean_dec(random);
    if (!blinded) {
        secp256k1_context_destroy(context);
        return NULL;
    }
    return context;
}

LEAN_EXPORT lean_obj_res btc_policy_node_key_public(b_lean_obj_arg handle)
{
    secp256k1_context *context = blinded_context();
    if (context == NULL)
        return lean_box(0);

    const struct node_key *key = lean_get_external_data(handle);
    secp256k1_pubkey point;
    unsigned char bytes[33];
    size_t size = sizeof(bytes);
    bool ok = secp256k1_ec_pubkey_create(context, &point, key->scalar) &&
        secp256k1_ec_pubkey_serialize(context, bytes, &size, &point, SECP256K1_EC_COMPRESSED);
    secp256k1_context_destroy(context);
    if (!ok || size != sizeof(bytes))
        return lean_box(0);
    lean_object *result = lean_alloc_sarray(1, size, size);
    memcpy(lean_sarray_cptr(result), bytes, size);
    RESULT(some, 1, result);
    return some;
}

static void *sign_on_stack(void *arg)
{
    struct signature_job *job = arg;
    secp256k1_ecdsa_signature signature;
    job->length = sizeof(job->der);
    if (secp256k1_ecdsa_sign(job->signing_context, &signature, job->digest, job->key,
                             secp256k1_nonce_function_rfc6979, NULL) &&
        secp256k1_ecdsa_signature_serialize_der(job->signing_context, job->der, &job->length, &signature))
        job->status = SIGNATURE_VALID;
    return NULL;
}

LEAN_EXPORT lean_obj_res btc_policy_node_key_sign(b_lean_obj_arg handle, b_lean_obj_arg digest)
{
    if (lean_sarray_size(digest) != 32)
        return lean_box(0);
    struct signature_stack stack;
    if (!signature_stack_open(&stack))
        return lean_box(0);
    struct signature_job *job = (void *)(stack.bytes + SIGNATURE_STACK_SIZE);
    secp256k1_context *context = blinded_context();
    lean_obj_res result = lean_box(0);
    if (context != NULL) {
        const struct node_key *key = lean_get_external_data(handle);
        job->signing_context = context;
        job->status = SIGNATURE_INVALID;
        signature_copy(job->key, key->scalar, sizeof(key->scalar));
        signature_copy(job->digest, lean_sarray_cptr(digest), sizeof(job->digest));
        if (signature_stack_run(stack, sign_on_stack, job) && job->status == SIGNATURE_VALID) {
            lean_object *bytes = lean_alloc_sarray(1, job->length, job->length);
            signature_copy(lean_sarray_cptr(bytes), job->der, job->length);
            RESULT(some, 1, bytes);
            result = some;
        }
    }
    signature_stack_close(stack);
    if (context != NULL)
        secp256k1_context_destroy(context);
    return result;
}

/* Core witnesses retain a typed DER+sighash value. The native byte buffer
 * from the same wiped-stack signer is consumed before returning. */
LEAN_EXPORT lean_obj_res btc_policy_node_sign_share(b_lean_obj_arg key, b_lean_obj_arg digest)
{
    lean_object *signed_der = btc_policy_node_key_sign(key, digest);
    if (lean_is_scalar(signed_der))
        return signed_der;
    lean_object *der = lean_ctor_get(signed_der, 0);
    lean_object *sig = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(sig, 0, lean_box(1));
    lean_ctor_set(sig, 1, lean_box(0));
    for (size_t i = lean_sarray_size(der); i > 0; --i) {
        lean_object *cons = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cons, 0, lean_box(lean_sarray_cptr(der)[i - 1]));
        lean_ctor_set(cons, 1, sig);
        sig = cons;
    }
    WIPE(lean_sarray_cptr(der), lean_sarray_size(der));
    lean_dec(signed_der);
    RESULT(some, 1, sig);
    return some;
}

static enum signature_status verify_der(const struct signature_job *job)
{
    const secp256k1_context *context = secp256k1_context_static;
    secp256k1_pubkey point;
    if (!secp256k1_ec_pubkey_parse(context, &point, job->key, sizeof(job->key)))
        return SIGNATURE_INVALID;
    secp256k1_ecdsa_signature signature;
    if (job->length > sizeof(job->der) || job->length == 0 ||
        !secp256k1_ecdsa_signature_parse_der(context, &signature, job->der, job->length))
        return SIGNATURE_BAD_DER;
    /* Verification rejects high-S signatures and zero or invalid scalars. */
    return secp256k1_ecdsa_verify(context, &signature, job->digest, &point)
        ? SIGNATURE_VALID : SIGNATURE_INVALID;
}

static void *verify_on_stack(void *arg)
{
    struct signature_job *job = arg;
    job->status = verify_der(job);
    return NULL;
}

LEAN_EXPORT uint8_t btc_policy_node_verify_signature(b_lean_obj_arg key, b_lean_obj_arg der,
                                                    b_lean_obj_arg digest)
{
    if (lean_sarray_size(key) != 33 || lean_sarray_size(digest) != 32 ||
        (lean_sarray_cptr(key)[0] != 2 && lean_sarray_cptr(key)[0] != 3))
        return SIGNATURE_INVALID;
    static pthread_once_t selftest = PTHREAD_ONCE_INIT;
    if (pthread_once(&selftest, secp256k1_selftest) != 0)
        return SIGNATURE_INVALID;
    struct signature_stack stack;
    if (!signature_stack_open(&stack))
        return SIGNATURE_INVALID;
    struct signature_job *job = (void *)(stack.bytes + SIGNATURE_STACK_SIZE);
    job->length = lean_sarray_size(der);
    signature_copy(job->key, lean_sarray_cptr(key), sizeof(job->key));
    signature_copy(job->digest, lean_sarray_cptr(digest), sizeof(job->digest));
    if (job->length <= sizeof(job->der))
        signature_copy(job->der, lean_sarray_cptr(der), job->length);
    enum signature_status status = signature_stack_run(stack, verify_on_stack, job)
        ? job->status : SIGNATURE_INVALID;
    signature_stack_close(stack);
    return status;
}

LEAN_EXPORT uint8_t btc_policy_node_verify_share(b_lean_obj_arg key, b_lean_obj_arg digest,
                                                b_lean_obj_arg signature)
{
    lean_object *der = lean_alloc_sarray(1, 0, 72);
    size_t size = 0;
    while (!lean_is_scalar(signature) && size <= 72) {
        uint8_t byte = lean_unbox(lean_ctor_get(signature, 0));
        signature = lean_ctor_get(signature, 1);
        if (lean_is_scalar(signature) && byte == 1 && size > 0) {
            lean_sarray_set_size(der, size);
            bool valid = btc_policy_node_verify_signature(key, der, digest) == SIGNATURE_VALID;
            WIPE(lean_sarray_cptr(der), size);
            lean_dec(der);
            return valid;
        }
        if (size == 72)
            break;
        lean_sarray_cptr(der)[size++] = byte;
    }
    WIPE(lean_sarray_cptr(der), size);
    lean_dec(der);
    return false;
}

/* The transport identity of the routable form. A node's TLS key is a fresh Ed25519 key in a
 * self-signed X.509 v3 certificate. The certificate is bound to a sealed secp256k1 key by one
 * extension: that key's low-S ECDSA signature, as 64 bytes of r then s, over a tagged hash of
 * the manifest hash and the 32-byte TLS public key. Every certificate has one length, so every
 * handshake does. Nothing else in the certificate is trusted, and no chain, name or validity
 * period is checked. */
static const char tls_binding_oid[] = "2.25.270205548249704595419336065827323936178";
/* A TLS message is a header record and a body record. Without this the second one waits for
 * the peer's delayed acknowledgement of the first. */
static void no_delay(int fd)
{
    int on = 1;
    (void)setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &on, sizeof(on));
}

static const unsigned char tls_channel_tag[] = "btc-policy/tls-channel-binding/v0";
static const unsigned char tls_coordinator_tag[] = "btc-policy/tls-coordinator-binding/v0";

struct tls {
    SSL_CTX *context;
    ASN1_OBJECT *binding;
    unsigned char manifest[32];
    unsigned char coordinator[33];
    size_t members;
    unsigned char keys[][33];
};

static void tls_destroy(void *data)
{
    struct tls *tls = data;
    SSL_CTX_free(tls->context);
    ASN1_OBJECT_free(tls->binding);
    free(tls);
}

static lean_external_class tls_class = {tls_destroy, node_key_foreach};

static bool tls_binding_digest(const struct tls *tls, const unsigned char *tag, size_t tag_size,
                               const unsigned char *tls_key, unsigned char digest[32])
{
    unsigned char message[64];
    memcpy(message, tls->manifest, 32);
    memcpy(message + 32, tls_key, 32);
    return secp256k1_tagged_sha256(secp256k1_context_static, digest, tag, tag_size, message, sizeof(message));
}

/* Verification rejects high-S signatures and zero or invalid scalars. */
static bool tls_binding_valid(const unsigned char key[33], const unsigned char digest[32],
                              const secp256k1_ecdsa_signature *proof)
{
    secp256k1_pubkey point;
    return secp256k1_ec_pubkey_parse(secp256k1_context_static, &point, key, 33) &&
        secp256k1_ecdsa_verify(secp256k1_context_static, proof, digest, &point);
}

/* Whether every element of one ASN.1 encoding, at every depth, has the definite, shortest
 * header DER requires, and every string and boolean its one DER form. The bit strings of a
 * certificate are a key and a signature, whole octets with no unused bits. */
static bool der_elements(const unsigned char *at, const unsigned char *end, int depth)
{
    while (at < end) {
        const unsigned char *body = at;
        long size;
        int tag, class;
        int form = ASN1_get_object(&body, &size, &tag, &class, end - at);
        bool nested = (form & V_ASN1_CONSTRUCTED) != 0;
        if ((form & 0x80) != 0 || (form & 1) != 0 || ASN1_object_size(nested, (int)size, tag) != body - at + size)
            return false;
        if (class == V_ASN1_UNIVERSAL && nested != (tag == V_ASN1_SEQUENCE || tag == V_ASN1_SET))
            return false;
        if (class == V_ASN1_UNIVERSAL && tag == V_ASN1_BOOLEAN && (size != 1 || (*body != 0 && *body != 0xff)))
            return false;
        if (class == V_ASN1_UNIVERSAL && tag == V_ASN1_BIT_STRING && (size == 0 || *body != 0))
            return false;
        if (nested && (depth == 0 || !der_elements(body, body + size, depth - 1)))
            return false;
        at = body + size;
    }
    return true;
}

/* WIR-39 step 1: one validity date, UTCTime as YYMMDDHHMMSSZ or GeneralizedTime as YYYYMMDDHHMMSSZ,
 * naming a real Gregorian date from year 1 and a time of day without a leap second. It is compared
 * with no clock and no other date. */
static bool validity_date(const ASN1_TIME *time)
{
    static const unsigned char month_days[12] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
    int type = time == NULL ? V_ASN1_UNDEF : ASN1_STRING_type(time);
    int length = type == V_ASN1_UTCTIME ? 13 : type == V_ASN1_GENERALIZEDTIME ? 15 : 0;
    if (length == 0 || ASN1_STRING_length(time) != length)
        return false;
    const unsigned char *text = ASN1_STRING_get0_data(time);
    unsigned pair[7];
    int pairs = length / 2;
    for (int i = 0; i < length - 1; ++i)
        if (text[i] < '0' || text[i] > '9')
            return false;
    for (int i = 0; i < pairs; ++i)
        pair[i] = (text[2 * i] - '0') * 10u + (text[2 * i + 1] - '0');
    const unsigned *rest = pair + pairs - 5;
    unsigned year = type == V_ASN1_GENERALIZEDTIME ? pair[0] * 100 + pair[1] : pair[0] + (pair[0] < 50 ? 2000 : 1900);
    unsigned month = rest[0], day = rest[1];
    if (text[length - 1] != 'Z' || year == 0 || month < 1 || month > 12)
        return false;
    bool leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    unsigned days = month_days[month - 1] + (month == 2 && leap ? 1u : 0u);
    return day >= 1 && day <= days && rest[2] <= 23 && rest[3] <= 59 && rest[4] <= 59;
}

/* WIR-39 step 1: whether the bytes are exactly one certificate in DER. OpenSSL's decoder also
 * takes BER. Encoding the certificate again finds what it normalizes: a stated default and
 * trailing bytes. It keeps the received bytes of the signed part and of each name, so the
 * signed part is encoded afresh and `der_elements` reads the names. */
static bool der_certificate(const unsigned char *der, size_t size)
{
    if (size == 0 || size > SSL_MAX_CERT_LIST_DEFAULT || !der_elements(der, der + size, 16))
        return false;
    const unsigned char *at = der;
    X509 *cert = d2i_X509(NULL, &at, (long)size);
    unsigned char *again = NULL;
    bool same = cert != NULL && validity_date(X509_get0_notBefore(cert)) &&
        validity_date(X509_get0_notAfter(cert)) && i2d_re_X509_tbs(cert, NULL) > 0 && i2d_X509(cert, &again) == (long)size &&
        memcmp(again, der, size) == 0;
    OPENSSL_free(again);
    X509_free(cert);
    return same;
}

static bool tls_leaf_key(X509 *cert, size_t der_size, unsigned char tls_key[32])
{
    if (der_size == 0)
        return false;
    X509_ALGOR *algorithm = NULL;
    int parameter_type;
    if (!X509_PUBKEY_get0_param(NULL, NULL, NULL, &algorithm, X509_get_X509_PUBKEY(cert)))
        return false;
    X509_ALGOR_get0(NULL, &parameter_type, NULL, algorithm);
    EVP_PKEY *key = X509_get0_pubkey(cert);
    size_t size = 32;
    if (parameter_type != V_ASN1_UNDEF || key == NULL || EVP_PKEY_get_base_id(key) != EVP_PKEY_ED25519 ||
        !EVP_PKEY_get_raw_public_key(key, tls_key, &size) || size != 32)
        return false;
    return true;
}

static const unsigned char *tls_proof(const struct tls *tls, X509 *cert, size_t der_size)
{
    int at = X509_get_ext_by_OBJ(cert, tls->binding, -1);
    if (at < 0)
        return NULL;
    X509_EXTENSION *extension = X509_get_ext(cert, at);
    if (der_size != TLS_BINDING_CERT_BYTES || X509_get_version(cert) != X509_VERSION_3 ||
        X509_get_ext_count(cert) != 1 || X509_EXTENSION_get_critical(extension))
        return NULL;
    const ASN1_OCTET_STRING *value = X509_EXTENSION_get_data(extension);
    return ASN1_STRING_length(value) == 64 ? ASN1_STRING_get0_data(value) : NULL;
}

/* Which sealed key, if any, a certificate of `der_size` bytes is bound to: 0 when it is not
 * usable, a size of 0 marking one that is not DER. `tls_key` receives its Ed25519 key. */
static uint32_t tls_classify(const struct tls *tls, X509 *cert, size_t der_size, unsigned char tls_key[32])
{
    if (!tls_leaf_key(cert, der_size, tls_key))
        return 0;
    const unsigned char *value = tls_proof(tls, cert, der_size);
    if (value == NULL)
        return TLS_ANONYMOUS;
    secp256k1_ecdsa_signature proof;
    unsigned char digest[32];
    if (!secp256k1_ecdsa_signature_parse_compact(secp256k1_context_static, &proof, value) ||
        !tls_binding_digest(tls, tls_channel_tag, sizeof(tls_channel_tag) - 1, tls_key, digest))
        return TLS_ANONYMOUS;
    for (size_t i = 0; i < tls->members; ++i)
        if (tls_binding_valid(tls->keys[i], digest, &proof))
            return TLS_MEMBER + (uint32_t)i;
    if (tls_binding_digest(tls, tls_coordinator_tag, sizeof(tls_coordinator_tag) - 1, tls_key, digest) &&
        tls_binding_valid(tls->coordinator, digest, &proof))
        return TLS_COORDINATOR;
    return TLS_ANONYMOUS;
}

/* WIR-38: the width of the certificate in a list that holds exactly one entry, and 0 when a second
 * entry or any other byte follows it. `list` starts at the list's 3-byte length. */
static size_t only_leaf(const unsigned char *list, size_t size)
{
    enum { widths = 3 + 3 + 2 };
    if (size < widths)
        return 0;
    size_t held = ((size_t)list[0] << 16) | ((size_t)list[1] << 8) | list[2];
    size_t leaf = ((size_t)list[3] << 16) | ((size_t)list[4] << 8) | list[5];
    if (held != size - 3 || leaf > size - widths)
        return 0;
    size_t extensions = ((size_t)list[6 + leaf] << 8) | list[7 + leaf];
    return extensions == size - widths - leaf ? leaf : 0;
}

/* Record the width of a leaf received alone and in DER, and 0 for any other message: only here are
 * its bytes at hand as they were sent. Initial TLS 1.3 certificates have an empty request context.
 * OpenSSL validates the entry's extensions and the proof of possession. A caller without a
 * certificate sends an empty list, which is not verified. */
static void tls_certificate_message(int writing, int version, int type, const void *data,
                                    size_t size, SSL *ssl, void *arg)
{
    (void)version;
    (void)arg;
    enum { list = SSL3_HM_HEADER_LENGTH + 1, der = list + 3 + 3 };
    const unsigned char *bytes = data;
    if (writing || type != SSL3_RT_HANDSHAKE || size < list ||
        bytes[0] != SSL3_MT_CERTIFICATE || bytes[SSL3_HM_HEADER_LENGTH] != 0)
        return;
    struct link *link = SSL_get_app_data(ssl);
    size_t leaf = only_leaf(bytes + list, size - list);
    ERR_set_mark();
    link->certificate_size = leaf != 0 && der_certificate(bytes + der, leaf) ? leaf : 0;
    ERR_pop_to_mark();
}

/* Replaces chain validation. A listener lets any caller with a usable certificate finish the
 * handshake and records who it is. A dialer fails the handshake unless the endpoint is the one
 * identity it expects, so no request byte is written to anyone else. */
static int tls_verify(X509_STORE_CTX *store, void *arg)
{
    const struct tls *tls = arg;
    SSL *ssl = X509_STORE_CTX_get_ex_data(store, SSL_get_ex_data_X509_STORE_CTX_idx());
    struct link *link = SSL_get_app_data(ssl);
    X509 *cert = X509_STORE_CTX_get0_cert(store);
    unsigned char tls_key[32];
    uint32_t found = cert == NULL ? 0 : tls_classify(tls, cert, link->certificate_size, tls_key);
    ERR_clear_error();
    if (found != 0) {
        const unsigned char *proof = tls_proof(tls, cert, link->certificate_size);
        memcpy(link->presented, tls_key, 32);
        link->presented_size = proof == NULL ? 32 : 96;
        if (proof != NULL)
            memcpy(link->presented + 32, proof, 64);
    }
    if (link->expect == TLS_PINNED && found != 0 && CRYPTO_memcmp(tls_key, link->pin, 32) == 0)
        found = TLS_PINNED;
    link->peer = found == 0 ? TLS_ANONYMOUS : found;
    if (found != 0 && (link->expect == TLS_ANONYMOUS || link->expect == found))
        return 1;
    X509_STORE_CTX_set_error(store, found == 0 ? X509_V_ERR_CERT_REJECTED : X509_V_ERR_APPLICATION_VERIFICATION);
    return 0;
}

/* Check the exchange deadline even while OpenSSL can keep making socket progress. */
static bool wire_ready(const struct link *link)
{
    if (link_poisoned(link)) {
        errno = ECANCELED;
        return false;
    }
    if (monotonic_ms() >= link->deadline) {
        errno = ETIMEDOUT;
        return false;
    }
    return true;
}

/* The socket under a TLS link. OpenSSL's own socket BIO writes without MSG_NOSIGNAL. */
static int wire_write(BIO *bio, const char *data, int size)
{
    const struct link *link = BIO_get_data(bio);
    BIO_clear_retry_flags(bio);
    if (!wire_ready(link))
        return -1;
    ssize_t sent = send(link->fd, data, (size_t)size, MSG_NOSIGNAL | MSG_DONTWAIT);
    if (sent < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR))
        BIO_set_retry_write(bio);
    return (int)sent;
}

static int wire_read(BIO *bio, char *data, int size)
{
    const struct link *link = BIO_get_data(bio);
    BIO_clear_retry_flags(bio);
    if (!wire_ready(link)) {
        /* A setup read deadline ends the read phase. Keep TLS writable for its refusal. */
        if (errno == ETIMEDOUT)
            BIO_set_retry_read(bio);
        return -1;
    }
    ssize_t got = recv(link->fd, data, (size_t)size, MSG_DONTWAIT);
    if (got < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR))
        BIO_set_retry_read(bio);
    return (int)got;
}

static long wire_ctrl(BIO *bio, int command, long number, void *pointer)
{
    (void)bio;
    (void)number;
    (void)pointer;
    return command == BIO_CTRL_FLUSH;
}

static BIO_METHOD *wire;

static void wire_create(void)
{
    wire = BIO_meth_new(BIO_get_new_index() | BIO_TYPE_SOURCE_SINK, "node link");
    if (wire == NULL || !BIO_meth_set_write(wire, wire_write) || !BIO_meth_set_read(wire, wire_read) ||
        !BIO_meth_set_ctrl(wire, wire_ctrl))
        abort();
}

/* Runs the handshake on a connected link, within the link's deadline. */
static bool link_secure(struct link *link, lean_object *context, uint32_t expect, bool dialing)
{
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    const struct tls *tls = lean_get_external_data(context);
    if (pthread_once(&once, wire_create) != 0)
        return false;
    BIO *socket = BIO_new(wire);
    link->ssl = SSL_new(tls->context);
    if (socket == NULL || link->ssl == NULL) {
        BIO_free(socket);
        return false;
    }
    BIO_set_data(socket, link);
    BIO_set_init(socket, 1);
    SSL_set_bio(link->ssl, socket, socket);
    if (!SSL_set_app_data(link->ssl, link))
        return false;
    lean_inc(context);
    link->tls = context;
    link->expect = expect;
    link->peer = TLS_ANONYMOUS;
    /* A listener asks for a certificate and takes a caller without one as anonymous. */
    SSL_set_verify(link->ssl, SSL_VERIFY_PEER, NULL);
    if (dialing)
        SSL_set_connect_state(link->ssl);
    else
        SSL_set_accept_state(link->ssl);
    for (;;) {
        ERR_clear_error();
        int done = SSL_do_handshake(link->ssl);
        if (done == 1)
            return !link_poisoned(link);
        if (!tls_retry(link, tls_error(link, done), true))
            return false;
    }
}

/* With a proof the certificate carries the binding extension and has the one bound length.
 * Without one it is bound to no sealed key, and its Ed25519 key is its whole identity. */
static X509 *tls_certificate(EVP_PKEY *key, const ASN1_OBJECT *binding, const unsigned char *der, size_t size)
{
    X509 *cert = X509_new();
    ASN1_OCTET_STRING *value = ASN1_OCTET_STRING_new();
    X509_EXTENSION *extension = NULL;
    secp256k1_ecdsa_signature signature;
    unsigned char proof[64];
    bool built = cert != NULL && value != NULL &&
        X509_set_version(cert, X509_VERSION_3) &&
        ASN1_INTEGER_set(X509_get_serialNumber(cert), 1) &&
        ASN1_TIME_set_string_X509(X509_getm_notBefore(cert), "19700101000000Z") &&
        ASN1_TIME_set_string_X509(X509_getm_notAfter(cert), "99991231235959Z") &&
        X509_NAME_add_entry_by_txt(X509_get_subject_name(cert), "CN", MBSTRING_ASC,
                                   (const unsigned char *)"btc-policy-node", -1, -1, 0) &&
        X509_set_issuer_name(cert, X509_get_subject_name(cert)) && X509_set_pubkey(cert, key);
    if (built && der != NULL)
        built = secp256k1_ecdsa_signature_parse_der(secp256k1_context_static, &signature, der, size) &&
            secp256k1_ecdsa_signature_serialize_compact(secp256k1_context_static, proof, &signature) &&
            ASN1_OCTET_STRING_set(value, proof, sizeof(proof)) &&
            (extension = X509_EXTENSION_create_by_OBJ(NULL, binding, 0, value)) != NULL &&
            X509_add_ext(cert, extension, -1);
    built = built && X509_sign(cert, key, NULL) > 0 &&
        (der == NULL || i2d_X509(cert, NULL) == TLS_BINDING_CERT_BYTES);
    X509_EXTENSION_free(extension);
    ASN1_OCTET_STRING_free(value);
    if (!built) {
        X509_free(cert);
        return NULL;
    }
    return cert;
}

static SSL_CTX *tls_context(X509 *cert, EVP_PKEY *key, struct tls *tls)
{
    SSL_CTX *context = SSL_CTX_new(TLS_method());
    if (context == NULL)
        return NULL;
    /* No resumption: every connection proves both certificates. Read plaintext is wiped. */
    SSL_CTX_set_options(context, SSL_OP_NO_TICKET | SSL_OP_NO_COMPRESSION | SSL_OP_NO_RENEGOTIATION |
                        SSL_OP_CLEANSE_PLAINTEXT | SSL_OP_IGNORE_UNEXPECTED_EOF |
                        SSL_OP_NO_RX_CERTIFICATE_COMPRESSION | SSL_OP_NO_TX_CERTIFICATE_COMPRESSION);
    SSL_CTX_set_session_cache_mode(context, SSL_SESS_CACHE_OFF);
    SSL_CTX_set_mode(context, SSL_MODE_ENABLE_PARTIAL_WRITE | SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER);
    SSL_CTX_set_cert_verify_callback(context, tls_verify, tls);
    SSL_CTX_set_msg_callback(context, tls_certificate_message);
    if (SSL_CTX_set_min_proto_version(context, TLS1_3_VERSION) &&
        SSL_CTX_set_max_proto_version(context, TLS1_3_VERSION) &&
        SSL_CTX_set_ciphersuites(context, "TLS_AES_256_GCM_SHA384:TLS_CHACHA20_POLY1305_SHA256") &&
        SSL_CTX_set1_groups_list(context, "X25519") && SSL_CTX_set1_sigalgs_list(context, "ed25519") &&
        SSL_CTX_set1_client_sigalgs_list(context, "ed25519") && SSL_CTX_set_num_tickets(context, 0) &&
        SSL_CTX_use_certificate(context, cert) && SSL_CTX_use_PrivateKey(context, key))
        return context;
    SSL_CTX_free(context);
    return NULL;
}

/* `members` holds every member's sealed channel key in node order, 33 bytes each. */
static struct tls *tls_sealed(b_lean_obj_arg manifest, b_lean_obj_arg coordinator, b_lean_obj_arg members)
{
    size_t count = lean_sarray_size(members) / 33;
    if (lean_sarray_size(manifest) != 32 || lean_sarray_size(coordinator) != 33 ||
        lean_sarray_size(members) != 33 * count)
        return NULL;
    struct tls *tls = calloc(1, sizeof(*tls) + 33 * count);
    if (tls == NULL)
        abort();
    tls->members = count;
    memcpy(tls->manifest, lean_sarray_cptr(manifest), 32);
    memcpy(tls->coordinator, lean_sarray_cptr(coordinator), 33);
    memcpy(tls->keys, lean_sarray_cptr(members), 33 * count);
    tls->binding = OBJ_txt2obj(tls_binding_oid, 1);
    return tls;
}

static lean_obj_res tls_finish(struct tls *tls, X509 *cert, EVP_PKEY *key)
{
    if (cert != NULL)
        tls->context = tls_context(cert, key, tls);
    X509_free(cert);
    EVP_PKEY_free(key);
    if (tls->context == NULL) {
        tls_destroy(tls);
        return lean_box(0);
    }
    RESULT(some, 1, lean_alloc_external(&tls_class, tls));
    return some;
}

/* A fresh TLS key in a certificate bound to `sealed`: a member's channel key, or the
 * coordinator auth key when `coordinator_bound` is set. */
LEAN_EXPORT lean_obj_res btc_policy_node_tls_create(b_lean_obj_arg sealed, b_lean_obj_arg manifest,
                                                   b_lean_obj_arg coordinator, b_lean_obj_arg members,
                                                   uint8_t coordinator_bound)
{
    struct tls *tls = tls_sealed(manifest, coordinator, members);
    if (tls == NULL)
        return lean_box(0);
    const unsigned char *tag = coordinator_bound ? tls_coordinator_tag : tls_channel_tag;
    size_t tag_size = (coordinator_bound ? sizeof(tls_coordinator_tag) : sizeof(tls_channel_tag)) - 1;
    EVP_PKEY *key = EVP_PKEY_Q_keygen(NULL, NULL, "ED25519");
    unsigned char tls_key[32];
    size_t size = sizeof(tls_key);
    lean_object *digest = lean_alloc_sarray(1, 32, 32);
    lean_object *proof = lean_box(0);
    X509 *cert = NULL;
    if (tls->binding != NULL && key != NULL && EVP_PKEY_get_raw_public_key(key, tls_key, &size) && size == 32 &&
        tls_binding_digest(tls, tag, tag_size, tls_key, lean_sarray_cptr(digest)))
        proof = btc_policy_node_key_sign(sealed, digest);
    lean_dec(digest);
    if (!lean_is_scalar(proof)) {
        lean_object *der = lean_ctor_get(proof, 0);
        cert = tls_certificate(key, tls->binding, lean_sarray_cptr(der), lean_sarray_size(der));
        lean_dec(proof);
    }
    return tls_finish(tls, cert, key);
}

static EVP_PKEY *tls_seeded(b_lean_obj_arg seed)
{
    if (lean_sarray_size(seed) == 0)
        return EVP_PKEY_Q_keygen(NULL, NULL, "ED25519");
    if (lean_sarray_size(seed) != 32)
        return NULL;
    return EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, NULL, lean_sarray_cptr(seed), 32);
}

/* A certificate bound to no sealed key. A 32-byte seed gives the same TLS key every time, so
 * that a configuration can pin it. An empty seed gives a fresh key. */
LEAN_EXPORT lean_obj_res btc_policy_node_tls_unbound(b_lean_obj_arg seed, b_lean_obj_arg manifest,
                                                    b_lean_obj_arg coordinator, b_lean_obj_arg members)
{
    struct tls *tls = tls_sealed(manifest, coordinator, members);
    if (tls == NULL)
        return lean_box(0);
    EVP_PKEY *key = tls_seeded(seed);
    X509 *cert = tls->binding != NULL && key != NULL ? tls_certificate(key, tls->binding, NULL, 0) : NULL;
    return tls_finish(tls, cert, key);
}

/* Builds the same certificate from a supplied proof over the seed's public key. */
LEAN_EXPORT lean_obj_res btc_policy_node_tls_with_proof(b_lean_obj_arg seed, b_lean_obj_arg der,
                                                       b_lean_obj_arg context)
{
    const struct tls *profile = lean_get_external_data(context);
    struct tls *tls = calloc(1, sizeof(*tls) + 33 * profile->members);
    if (tls == NULL)
        abort();
    tls->members = profile->members;
    memcpy(tls->manifest, profile->manifest, 32);
    memcpy(tls->coordinator, profile->coordinator, 33);
    memcpy(tls->keys, profile->keys, 33 * profile->members);
    tls->binding = OBJ_dup(profile->binding);
    EVP_PKEY *key = tls_seeded(seed);
    X509 *cert = tls->binding != NULL && key != NULL
        ? tls_certificate(key, tls->binding, lean_sarray_cptr(der), lean_sarray_size(der)) : NULL;
    return tls_finish(tls, cert, key);
}

LEAN_EXPORT uint8_t btc_policy_node_verify_compact(b_lean_obj_arg key, b_lean_obj_arg digest,
                                                    b_lean_obj_arg signature)
{
    secp256k1_ecdsa_signature proof;
    return lean_sarray_size(key) == 33 && lean_sarray_size(digest) == 32 &&
        lean_sarray_size(signature) == 64 &&
        secp256k1_ecdsa_signature_parse_compact(secp256k1_context_static, &proof, lean_sarray_cptr(signature)) &&
        tls_binding_valid(lean_sarray_cptr(key), lean_sarray_cptr(digest), &proof);
}

LEAN_EXPORT lean_obj_res btc_policy_node_link_presented(b_lean_obj_arg handle)
{
    const struct link *link = lean_get_external_data(handle);
    lean_object *bytes = lean_alloc_sarray(1, link->presented_size, link->presented_size);
    memcpy(lean_sarray_cptr(bytes), link->presented, link->presented_size);
    return bytes;
}

/* The Ed25519 public key a seed stands for. */
LEAN_EXPORT lean_obj_res btc_policy_node_tls_public(b_lean_obj_arg seed)
{
    EVP_PKEY *key = lean_sarray_size(seed) == 32 ? tls_seeded(seed) : NULL;
    lean_object *bytes = lean_alloc_sarray(1, 32, 32);
    size_t size = 32;
    bool read = key != NULL && EVP_PKEY_get_raw_public_key(key, lean_sarray_cptr(bytes), &size) && size == 32;
    EVP_PKEY_free(key);
    ERR_clear_error();
    if (!read) {
        lean_dec(bytes);
        return lean_box(0);
    }
    RESULT(some, 1, bytes);
    return some;
}

/* The identity code of a DER certificate, or zero for one this node could never take. */
LEAN_EXPORT uint32_t btc_policy_node_tls_classify(b_lean_obj_arg context, b_lean_obj_arg der)
{
    const unsigned char *data = lean_sarray_cptr(der);
    unsigned char tls_key[32];
    size_t size = lean_sarray_size(der);
    X509 *cert = der_certificate(data, size) ? d2i_X509(NULL, &data, (long)size) : NULL;
    uint32_t found = cert == NULL ? 0 : tls_classify(lean_get_external_data(context), cert, size, tls_key);
    X509_free(cert);
    ERR_clear_error();
    return found;
}

/* The TCP addresses of a host, for routing only: what answers there proves itself in the
 * handshake or is not spoken to. An IP literal never reaches a name service. The caller
 * frees the list. */
static bool numeric_host(const char *name)
{
    unsigned char raw[sizeof(struct in6_addr)];
    return inet_pton(AF_INET, name, raw) == 1 || inet_pton(AF_INET6, name, raw) == 1;
}

static struct addrinfo *resolve_address(const char *name, uint16_t port, bool numeric)
{
    char service[8];
    snprintf(service, sizeof(service), "%u", (unsigned)port);
    struct addrinfo hints = {.ai_family = AF_UNSPEC, .ai_socktype = SOCK_STREAM,
                             .ai_flags = AI_NUMERICSERV | (numeric ? AI_NUMERICHOST : 0)};
    struct addrinfo *found = NULL;
    return getaddrinfo(name, service, &hints, &found) == 0 ? found : NULL;
}

static struct addrinfo *resolve_host(b_lean_obj_arg host, uint16_t port)
{
    const char *name = lean_string_cstr(host);
    return strlen(name) == lean_string_size(host) - 1 ? resolve_address(name, port, numeric_host(name)) : NULL;
}

/* NSS can remain blocked after a dial is cancelled. Give that lookup only its own public
 * arguments and a wakeup descriptor. A bounded number can outlive their callers. */
static _Atomic unsigned active_lookups;

struct lookup {
    _Atomic unsigned refs;
    _Atomic bool abandoned;
    _Atomic bool done;
    struct addrinfo *found;
    int ready;
    uint16_t port;
    char name[254];
};

static void lookup_release(struct lookup *lookup)
{
    if (atomic_fetch_sub(&lookup->refs, 1) != 1)
        return;
    if (lookup->found != NULL)
        freeaddrinfo(lookup->found);
    if (lookup->ready >= 0)
        close(lookup->ready);
    free(lookup);
    atomic_fetch_sub(&active_lookups, 1);
}

static void *lookup_run(void *data)
{
    struct lookup *lookup = data;
    if (!atomic_load(&lookup->abandoned))
        lookup->found = resolve_address(lookup->name, lookup->port, false);
    /* The release/acquire on done publishes the list; the event only wakes the poll. */
    atomic_store(&lookup->done, true);
    while (eventfd_write(lookup->ready, 1) < 0 && errno == EINTR)
        continue;
    lookup_release(lookup);
    return NULL;
}

static bool lookup_start(struct lookup *lookup)
{
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0)
        return false;
    pthread_t thread;
    bool started = pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED) == 0 &&
        create_thread(&thread, &attr, lookup_run, lookup) == 0;
    pthread_attr_destroy(&attr);
    return started;
}

static struct addrinfo *resolve_dial(const struct link *link, b_lean_obj_arg host, uint16_t port)
{
    const char *name = lean_string_cstr(host);
    size_t length = strlen(name);
    if (length != lean_string_size(host) - 1 || length > 253 || !wire_ready(link))
        return NULL;
    if (numeric_host(name))
        return resolve_address(name, port, true);

    unsigned count = atomic_load(&active_lookups);
    do {
        if (count >= GUARD_LINKS)
            return NULL;
    } while (!atomic_compare_exchange_weak(&active_lookups, &count, count + 1));

    struct lookup *lookup = calloc(1, sizeof(*lookup));
    if (lookup == NULL)
        abort();
    atomic_init(&lookup->refs, 1);
    atomic_init(&lookup->abandoned, false);
    atomic_init(&lookup->done, false);
    lookup->ready = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
    lookup->port = port;
    memcpy(lookup->name, name, length + 1);
    struct addrinfo *found = NULL;
    if (lookup->ready >= 0) {
        atomic_store(&lookup->refs, 2);
        if (lookup_start(lookup)) {
            struct pollfd ready = {lookup->ready, POLLIN, 0};
            while (wire_ready(link)) {
                uint64_t now = monotonic_ms();
                uint64_t left = now < link->deadline ? link->deadline - now : 0;
                int result = poll(&ready, 1, left < 20 ? (int)left : 20);
                if (result > 0 && atomic_load(&lookup->done)) {
                    found = lookup->found;
                    lookup->found = NULL;
                    break;
                }
                if (result < 0 && errno != EINTR)
                    break;
            }
            atomic_store(&lookup->abandoned, true);
        } else {
            lookup_release(lookup);
        }
    }
    lookup_release(lookup);
    return found;
}

/* Prints an IPv4 or IPv6 socket address without its port. */
static bool address_text(const struct sockaddr *address, char text[INET6_ADDRSTRLEN])
{
    if (address->sa_family == AF_INET)
        return inet_ntop(AF_INET, &((const struct sockaddr_in *)address)->sin_addr, text, INET6_ADDRSTRLEN) != NULL;
    return address->sa_family == AF_INET6 &&
        inet_ntop(AF_INET6, &((const struct sockaddr_in6 *)address)->sin6_addr, text, INET6_ADDRSTRLEN) != NULL;
}

static lean_object *address_texts(const struct addrinfo *found)
{
    lean_object *texts = lean_mk_empty_array();
    for (const struct addrinfo *at = found; at != NULL; at = at->ai_next) {
        char text[INET6_ADDRSTRLEN];
        if (address_text(at->ai_addr, text))
            texts = lean_array_push(texts, lean_mk_string(text));
    }
    return texts;
}

/* The addresses a host name stands for, as text, in resolver order. */
LEAN_EXPORT lean_obj_res btc_policy_node_resolve(b_lean_obj_arg host)
{
    struct addrinfo *found = resolve_host(host, 1);
    lean_object *texts = address_texts(found);
    if (found != NULL)
        freeaddrinfo(found);
    return texts;
}

static bool link_connect(struct link *link, const struct sockaddr *address, socklen_t length)
{
    bool connected = connect(link->fd, address, length) == 0;
    if (!connected && errno == EINPROGRESS && link_wait(link, POLLOUT)) {
        int error = 0;
        socklen_t size = sizeof(error);
        connected = getsockopt(link->fd, SOL_SOCKET, SO_ERROR, &error, &size) == 0 && error == 0;
    }
    return connected;
}

/* One address of the dialed host. Poison aborts a registered socket only once it is
 * connecting: disconnecting one that has not called connect changes nothing. So the bit is
 * read again after the connect, and a publication after that read finds a socket it can
 * abort. An address that fails leaves the guard's table before the next is tried. */
static bool link_reach(struct link *link, struct guard *guard, const struct addrinfo *at)
{
    link->fd = socket(at->ai_family, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    if (link->fd < 0)
        return false;
    no_delay(link->fd);
    if (link_register(link, guard) && (atomic_load(&guard->cell) & GUARD_POISONED) == 0 &&
        link_connect(link, at->ai_addr, at->ai_addrlen) && (atomic_load(&guard->cell) & GUARD_POISONED) == 0)
        return true;
    if (link->slot >= 0)
        link_abort(link->fd);
    link_unregister(link);
    close(link->fd);
    link->fd = -1;
    return false;
}

LEAN_EXPORT lean_obj_res btc_policy_node_link_address(b_lean_obj_arg state, b_lean_obj_arg host,
                                                      uint16_t port, uint64_t millis)
{
    struct addrinfo *found = resolve_host(host, port);
    if (found == NULL)
        return lean_box(0);
    struct link *link = malloc(sizeof(*link));
    if (link == NULL)
        abort();
    *link = (struct link){.guard = state, .fd = -1, .slot = -1,
                          .deadline = deadline_after(monotonic_ms(), millis)};
    lean_inc(state);
    lean_object *handle = lean_alloc_external(&link_class, link);
    bool reached = link_reach(link, lean_get_external_data(state), found);
    freeaddrinfo(found);
    if (!reached) {
        lean_dec(handle);
        return lean_box(0);
    }
    RESULT(some, 1, handle);
    return some;
}

/* Dials one static host over TLS 1.3: an IPv4 or IPv6 literal, or a host name resolved for
 * this dial, with addresses tried in resolver order until one authenticates. One deadline
 * covers waiting for the resolver, every connect and the handshakes. The link enters the
 * guard's table before its first packet, so poison aborts it
 * during the handshake too. `expect` names the one identity the endpoint must prove, with
 * `pin` as its Ed25519 key when that is TLS_PINNED. The addresses found go to the reference
 * `heard` before the first connect. */
LEAN_EXPORT lean_obj_res btc_policy_node_link_dial(b_lean_obj_arg state, b_lean_obj_arg context,
                                                  b_lean_obj_arg host, uint16_t port, uint32_t expect,
                                                  b_lean_obj_arg pin, uint64_t millis, b_lean_obj_arg heard)
{
    if (expect <= TLS_ANONYMOUS || (expect == TLS_PINNED) != (lean_sarray_size(pin) == 32))
        return lean_box(0);
    struct link *link = malloc(sizeof(*link));
    if (link == NULL)
        abort();
    *link = (struct link){.guard = state, .fd = -1, .slot = -1,
                          .deadline = deadline_after(monotonic_ms(), millis)};
    lean_inc(state);
    if (expect == TLS_PINNED)
        memcpy(link->pin, lean_sarray_cptr(pin), 32);
    lean_object *handle = lean_alloc_external(&link_class, link);
    struct guard *guard = lean_get_external_data(state);
    struct addrinfo *found = resolve_dial(link, host, port);
    if (found != NULL)
        lean_dec(lean_st_ref_swap(heard, address_texts(found)));
    bool reached = false;
    for (const struct addrinfo *at = found; at != NULL && !reached; at = at->ai_next) {
        if (monotonic_ms() >= link->deadline || link_poisoned(link))
            break;
        if (link_reach(link, guard, at)) {
            reached = link_secure(link, context, expect, true);
            if (!reached)
                link_release(link);
        }
    }
    if (found != NULL)
        freeaddrinfo(found);
    if (!reached) {
        lean_dec(handle);
        return lean_box(0);
    }
    RESULT(some, 1, handle);
    return some;
}

static void listener_destroy(void *data)
{
    close(*(int *)data);
    free(data);
}

static lean_external_class listener_class = {listener_destroy, node_key_foreach};

/* Binds the first address of `host`: an IP literal, a wildcard address, or a host name. An
 * IPv6 socket takes IPv4 connections too, which only the IPv6 wildcard address receives. */
LEAN_EXPORT lean_obj_res btc_policy_node_tls_listen(b_lean_obj_arg host, uint16_t port, uint32_t backlog)
{
    struct addrinfo *found = resolve_host(host, port);
    int fd = found != NULL ? socket(found->ai_family, SOCK_STREAM | SOCK_CLOEXEC, 0) : -1;
    int *held = malloc(sizeof(*held));
    if (held == NULL)
        abort();
    int reuse = 1, only = 0;
    bool bound = fd >= 0 && setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &reuse, sizeof(reuse)) == 0 &&
        (found->ai_family != AF_INET6 || setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &only, sizeof(only)) == 0) &&
        bind(fd, found->ai_addr, found->ai_addrlen) == 0 && listen(fd, (int)backlog) == 0;
    if (found != NULL)
        freeaddrinfo(found);
    if (!bound) {
        if (fd >= 0)
            close(fd);
        free(held);
        return lean_box(0);
    }
    *held = fd;
    RESULT(some, 1, lean_alloc_external(&listener_class, held));
    return some;
}

/* Blocks for the next connection. `none` is an accept that failed; the caller tries again. */
LEAN_EXPORT lean_obj_res btc_policy_node_tls_accept(b_lean_obj_arg listener)
{
    int fd;
    struct sockaddr_storage source;
    socklen_t size;
    do {
        size = sizeof(source);
        fd = accept4(*(int *)lean_get_external_data(listener), (struct sockaddr *)&source, &size,
                     SOCK_NONBLOCK | SOCK_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0)
        return lean_box(0);
    no_delay(fd);
    struct link *link = malloc(sizeof(*link));
    if (link == NULL)
        abort();
    uint64_t arrived = monotonic_ms();
    *link = (struct link){.fd = fd, .slot = -1, .arrived = arrived, .deadline = deadline_after(arrived, 5000)};
    if (!address_text((const struct sockaddr *)&source, link->source))
        link->source[0] = '\0';
    RESULT(some, 1, lean_alloc_external(&link_class, link));
    return some;
}

/* A bounded wait lets the caller change the protocol on this same listener. */
LEAN_EXPORT uint8_t btc_policy_node_listener_pending(b_lean_obj_arg listener, uint32_t millis)
{
    struct pollfd event = {*(int *)lean_get_external_data(listener), POLLIN, 0};
    return poll(&event, 1, (int)millis) > 0 && (event.revents & POLLIN) != 0;
}

LEAN_EXPORT uint8_t btc_policy_node_link_arm_from_arrival(b_lean_obj_arg handle, uint64_t millis)
{
    struct link *link = lean_get_external_data(handle);
    link->deadline = deadline_after(link->arrived, millis);
    return monotonic_ms() < link->deadline;
}

LEAN_EXPORT lean_obj_res btc_policy_node_link_source(b_lean_obj_arg handle)
{
    return lean_mk_string(((const struct link *)lean_get_external_data(handle))->source);
}

/* The local address a connection arrived at: `a.b.c.d:port`, or `[address]:port` on an IPv6
 * socket. The caller puts it in the manifest's form. */
LEAN_EXPORT lean_obj_res btc_policy_node_link_local(b_lean_obj_arg handle)
{
    const struct link *link = lean_get_external_data(handle);
    struct sockaddr_storage address;
    socklen_t size = sizeof(address);
    char host[INET6_ADDRSTRLEN], text[INET6_ADDRSTRLEN + 10] = "";
    if (getsockname(link->fd, (struct sockaddr *)&address, &size) == 0 &&
        address_text((const struct sockaddr *)&address, host)) {
        if (address.ss_family == AF_INET)
            snprintf(text, sizeof(text), "%s:%u", host,
                     (unsigned)ntohs(((const struct sockaddr_in *)&address)->sin_port));
        else
            snprintf(text, sizeof(text), "[%s]:%u", host,
                     (unsigned)ntohs(((const struct sockaddr_in6 *)&address)->sin6_port));
    }
    return lean_mk_string(text);
}

/* One deadline for the reads and the reply that follow on an inbound connection. */
LEAN_EXPORT uint8_t btc_policy_node_link_arm(b_lean_obj_arg handle, uint64_t millis)
{
    struct link *link = lean_get_external_data(handle);
    link->deadline = deadline_after(monotonic_ms(), millis);
    return 1;
}

/* The listener's handshake. Returns the caller's identity code, or zero when it failed. */
LEAN_EXPORT uint32_t btc_policy_node_link_admit(b_lean_obj_arg context, b_lean_obj_arg handle)
{
    struct link *link = lean_get_external_data(handle);
    if (link->guard != NULL || link->ssl != NULL || link->fd < 0)
        return 0;
    return link_secure(link, context, TLS_ANONYMOUS, false) ? link->peer : 0;
}

/* Writes one response on an inbound connection and ends the stream in order. The socket is
 * corked across the header record, the body record and close_notify, so they leave together:
 * a caller that closes as soon as it has the body cannot cut off the last record, and a
 * response has one length on the wire whatever the caller's timing. */
LEAN_EXPORT uint8_t btc_policy_node_link_reply(b_lean_obj_arg handle, b_lean_obj_arg header, b_lean_obj_arg body)
{
    struct link *link = lean_get_external_data(handle);
    if (link->guard != NULL || link->fd < 0 || link->header != NULL)
        return 0;
    int cork = 1;
    (void)setsockopt(link->fd, IPPROTO_TCP, TCP_CORK, &cork, sizeof(cork));
    link->header = header;
    link->payload = body;
    link->sent = 0;
    bool written = link_send(link, true);
    link->header = link->payload = NULL;
    if (written && link->ssl != NULL) {
        for (;;) {
            ERR_clear_error();
            int done = SSL_shutdown(link->ssl);
            if (done > 0)
                break;
            int why = tls_error(link, done);
            /* A half-close is enough once the alert has been written. */
            if (done == 0 && why != SSL_ERROR_WANT_WRITE)
                break;
            if (!tls_retry(link, why, true)) {
                written = false;
                break;
            }
        }
    }
    cork = 0;
    (void)setsockopt(link->fd, IPPROTO_TCP, TCP_CORK, &cork, sizeof(cork));
    if (written)
        shutdown(link->fd, SHUT_WR);
    return written;
}

/* Writes one response on an inbound connection, TLS or plaintext, and leaves the stream open
 * for the next request: the escape wallet's two exchanges share one connection. */
LEAN_EXPORT uint8_t btc_policy_node_link_answer(b_lean_obj_arg handle, b_lean_obj_arg header, b_lean_obj_arg body)
{
    struct link *link = lean_get_external_data(handle);
    if (link->guard != NULL || link->fd < 0 || link->header != NULL)
        return 0;
    link->header = header;
    link->payload = body;
    link->sent = 0;
    bool written = link_send(link, true);
    link->header = link->payload = NULL;
    return written;
}

/* An empty owner-only file that no other user could open between its creation and its first
   write. An existing name, a symbolic link included, fails. */
LEAN_EXPORT uint8_t btc_policy_node_create_private(b_lean_obj_arg path)
{
    int fd = open(lean_string_cstr(path), O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC,
                  S_IRUSR | S_IWUSR);
    if (fd < 0)
        return 0;
    return (uint8_t)(close(fd) == 0);
}

/* MAN-40: the filesystem keeps no meaningful mode bits, so setting them may fail there. */
static bool modeless(int fd)
{
    struct statfs fs;
    return fstatfs(fd, &fs) == 0 &&
           (fs.f_type == MSDOS_SUPER_MAGIC || fs.f_type == EXFAT_SUPER_MAGIC);
}

/* Write a new owner-only file, whatever the umask, without following links or replacing names. */
static uint8_t write_new_file(b_lean_obj_arg path, b_lean_obj_arg bytes, bool public_artifact)
{
    const char *name = lean_string_cstr(path);
    int fd = open(name, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC,
                  S_IRUSR | S_IWUSR);
    if (fd < 0)
        return 0;
    const unsigned char *data = lean_sarray_cptr(bytes);
    size_t size = lean_sarray_size(bytes), written = 0;
    bool owned = fchmod(fd, S_IRUSR | S_IWUSR) == 0 || (public_artifact && modeless(fd));
    if (owned && !public_artifact) {
        struct stat info;
        owned = fstat(fd, &info) == 0 && info.st_uid == geteuid() &&
                (info.st_mode & 0777) == (S_IRUSR | S_IWUSR);
    }
    while (owned && written < size) {
        ssize_t count = write(fd, data + written, size - written);
        if (count < 0 && errno == EINTR)
            continue;
        if (count <= 0)
            break;
        written += (size_t)count;
    }
    bool done = owned && written == size;
    if (close(fd) != 0)
        done = false;
    if (!done)
        unlink(name);
    return (uint8_t)done;
}

LEAN_EXPORT uint8_t btc_policy_node_write_private(b_lean_obj_arg path, b_lean_obj_arg bytes,
                                                  uint8_t public_artifact)
{
    return write_new_file(path, bytes, public_artifact);
}

static bool secret_space(unsigned char c)
{
    return c == ' ' || c == '\t' || c == '\n' || c == '\r';
}

enum secret_fault {
    SECRET_READ = 0, SECRET_MISSING = 1, SECRET_LINK = 2, SECRET_IRREGULAR = 3, SECRET_SHARED = 4,
    SECRET_LARGE = 5
};

/* Opens a secret file without following a last link and without waiting for the writer of a pipe.
   The checks read the opened file, so they are about the bytes that are read. */
static int open_secret(const char *path, enum secret_fault *fault)
{
    struct stat info;
    int fd = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) {
        *fault = errno == ENOENT ? SECRET_MISSING : errno == ELOOP ? SECRET_LINK :
                 errno == ENXIO ? SECRET_IRREGULAR : SECRET_READ;
        return -1;
    }
    if (fstat(fd, &info) != 0)
        *fault = SECRET_READ;
    else if (!S_ISREG(info.st_mode))
        *fault = SECRET_IRREGULAR;
    else if (info.st_uid != geteuid() || (info.st_mode & 077) != 0)
        *fault = SECRET_SHARED;
    else
        return fd;
    close(fd);
    return -1;
}

/* A secret file's contents without surrounding white space, read into locked memory that is
   wiped before return, so the returned array is the only copy. More than `capacity` bytes, or a
   file that cannot be read whole, is a fault. */
LEAN_EXPORT lean_obj_res btc_policy_node_read_secret_file(b_lean_obj_arg path, uint32_t capacity, uint8_t trim)
{
    enum secret_fault fault = SECRET_READ;
    lean_object *bytes = NULL;
    size_t size = (size_t)capacity + 1;
    unsigned char *buffer = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buffer == MAP_FAILED)
        goto refused;
    if (mlock(buffer, size) != 0) {
        munmap(buffer, size);
        goto refused;
    }
    (void)madvise(buffer, size, MADV_DONTDUMP);
    size_t len = 0;
    int fd = open_secret(lean_string_cstr(path), &fault);
    if (fd >= 0) {
        bool whole = false;
        while (len < size) {
            ssize_t count = read(fd, buffer + len, size - len);
            if (count < 0 && errno == EINTR)
                continue;
            if (count <= 0) {
                whole = count == 0;
                break;
            }
            len += (size_t)count;
        }
        close(fd);
        if (len == size)
            fault = SECRET_LARGE;
        else if (whole) {
            size_t start = 0;
            while (trim && start < len && secret_space(buffer[start]))
                ++start;
            while (trim && len > start && secret_space(buffer[len - 1]))
                --len;
            bytes = lean_alloc_sarray(1, len - start, len - start);
            memcpy(lean_sarray_cptr(bytes), buffer + start, len - start);
        }
    }
    WIPE(buffer, size);
    munlock(buffer, size);
    munmap(buffer, size);
    if (bytes != NULL) {
        RESULT(ok, 1, bytes);
        return ok;
    }
refused:;
    RESULT(error, 0, lean_box(fault));
    return error;
}

LEAN_EXPORT uint8_t btc_policy_node_harden_process(void)
{
    struct rlimit no_core = {0, 0};
    bool hardened = setrlimit(RLIMIT_CORE, &no_core) == 0 &&
                    prctl(PR_SET_DUMPABLE, 0L, 0L, 0L, 0L) == 0;
    return (uint8_t)hardened;
}

#ifdef NODE_SIGNATURE_STACK_TEST
/* Standalone test, compiled without Lean callers. Report only match flags. */
enum probe_call { PROBE_SIGN, PROBE_SERIALIZE, PROBE_PARSE, PROBE_VERIFY };

struct signature_probe {
    secp256k1_context *context;
    secp256k1_ecdsa_signature planted;
    secp256k1_pubkey point;
    unsigned char key[32], digest[32], der[72];
    size_t length;
    enum probe_call call;
    bool accept;
    int result;
};

static void *signature_probe_work(void *arg)
{
    struct signature_probe *p = arg;
    secp256k1_ecdsa_signature sig;
    unsigned char der[72], invalid_key[32] = {0};
    size_t length = p->accept ? sizeof(der) : 1;
    switch (p->call) {
    case PROBE_SIGN:
        p->result = secp256k1_ecdsa_sign(p->context, &sig, p->digest,
                                        p->accept ? p->key : invalid_key, NULL, NULL);
        break;
    case PROBE_SERIALIZE:
        p->result = secp256k1_ecdsa_signature_serialize_der(p->context, der, &length, &p->planted);
        break;
    case PROBE_PARSE:
        p->result = secp256k1_ecdsa_signature_parse_der(p->context, &sig, p->der, p->length);
        break;
    case PROBE_VERIFY:
        p->result = secp256k1_ecdsa_verify(p->context, &p->planted, p->digest, &p->point);
        break;
    }
    WIPE(&sig, sizeof(sig));
    WIPE(der, sizeof(der));
    return NULL;
}

static bool probe_contains(struct signature_stack stack, const unsigned char *bytes, size_t length)
{
    return memmem(stack.bytes, SIGNATURE_STACK_SIZE, bytes, length) != NULL;
}

int main(void)
{
    static const char *const name[] = {"sign", "serialize", "parse", "verify"};
    static const unsigned char tag[] = "btc-policy/coord-request/v0";
    struct signature_probe p = {.context = secp256k1_context_create(SECP256K1_CONTEXT_NONE)};
    unsigned char pin[6], compact[64], reverse[64], der[72];
    size_t length = sizeof(der);
    if (!btc_policy_node_harden_process() ||
        getrandom(p.key, sizeof(p.key), 0) != sizeof(p.key) ||
        getrandom(pin, sizeof(pin), 0) != sizeof(pin))
        return 2;
    for (size_t i = 0; i < sizeof(pin); ++i)
        pin[i] = '0' + pin[i] % 10;
    if (!secp256k1_tagged_sha256(p.context, p.digest, tag, sizeof(tag) - 1, pin, sizeof(pin)) ||
        !secp256k1_ec_pubkey_create(p.context, &p.point, p.key) ||
        !secp256k1_ecdsa_sign(p.context, &p.planted, p.digest, p.key, NULL, NULL) ||
        !secp256k1_ecdsa_signature_serialize_compact(p.context, compact, &p.planted) ||
        !secp256k1_ecdsa_signature_serialize_der(p.context, der, &length, &p.planted) ||
        length >= sizeof(p.der))
        return 2;
    WIPE(pin, sizeof(pin));
    for (size_t i = 0; i < 32; ++i) {
        reverse[i] = compact[31 - i];
        reverse[32 + i] = compact[63 - i];
    }
    int failed = 0;
    for (unsigned call = PROBE_SIGN; call <= PROBE_VERIFY; ++call) {
        for (int accept = 1; accept >= 0; --accept) {
            struct signature_stack stack;
            if (!signature_stack_open(&stack))
                return 2;
            memcpy(p.der, der, length);
            p.length = length;
            p.call = (enum probe_call)call;
            p.accept = accept;
            if (call == PROBE_PARSE && !accept) {
                /* Both integers fit in the DER sequence, followed by an extra byte. */
                ++p.der[1];
                p.der[p.length++] = 0;
            }
            if (call == PROBE_VERIFY && !accept)
                p.digest[0] ^= 1;
            bool ran = signature_stack_run(stack, signature_probe_work, &p);
            bool r = probe_contains(stack, compact, 32) || probe_contains(stack, reverse, 32);
            bool s = probe_contains(stack, compact + 32, 32) || probe_contains(stack, reverse + 32, 32);
            bool encoded = probe_contains(stack, der, length);
            bool digest = probe_contains(stack, p.digest, sizeof(p.digest));
            unsigned char nonzero = 0;
            for (size_t i = 0; i < SIGNATURE_STACK_SIZE; ++i)
                nonzero |= stack.bytes[i];
            signature_stack_close(stack);
            printf("%s %s: result=%d r=%d s=%d DER=%d digest=%d stack=%s\n",
                   name[call], accept ? "success" : "failure",
                   p.result, r, s, encoded, digest, nonzero ? "dirty" : "zero");
            if (!ran || p.result != accept)
                failed = 2;
            else if ((nonzero || r || s || encoded || digest) && !failed)
                failed = 1;
        }
    }
    secp256k1_context_destroy(p.context);
    WIPE(&p, sizeof(p));
    WIPE(compact, sizeof(compact));
    WIPE(reverse, sizeof(reverse));
    WIPE(der, sizeof(der));
    return failed;
}
#endif

/* MAN-40: the namespace a ceremony writes into. 0 for a directory of this user that neither group nor
   other may write, 1 for one they may, 2 for a directory on a filesystem that keeps no meaningful mode
   bits (vfat or exfat), 3 for a path that is not a directory this process can inspect, 4 for a
   directory of another user. */
LEAN_EXPORT uint8_t btc_policy_node_directory_namespace(b_lean_obj_arg path)
{
    struct stat info;
    struct statfs fs;
    if (stat(lean_string_cstr(path), &info) != 0 || !S_ISDIR(info.st_mode) ||
        statfs(lean_string_cstr(path), &fs) != 0)
        return 3;
    if (fs.f_type == MSDOS_SUPER_MAGIC || fs.f_type == EXFAT_SUPER_MAGIC)
        return 2;
    if (info.st_uid != geteuid())
        return 4;
    return (info.st_mode & 022) != 0 ? 1 : 0;
}

/* MAN-32: a new owner-only directory, whatever the umask. The mode is set through the path because
   a umask that hides the owner's bits also stops an open. Nobody else can replace the name: the
   parent is this user's and not writable by group or other (MAN-40). */
LEAN_EXPORT uint8_t btc_policy_operator_create_ceremony_dir(b_lean_obj_arg path)
{
    const char *name = lean_string_cstr(path);
    if (mkdir(name, S_IRWXU) != 0)
        return 0;
    if (chmod(name, S_IRWXU) == 0)
        return 1;
    int fd = open(name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    bool made = fd >= 0 && modeless(fd);
    if (fd >= 0)
        close(fd);
    if (!made)
        rmdir(name);
    return (uint8_t)made;
}

/* MAN-32: publish atomically, leaving any existing destination entry untouched. */
LEAN_EXPORT uint8_t btc_policy_operator_seal_publish(b_lean_obj_arg stage, b_lean_obj_arg final)
{
    return renameat2(AT_FDCWD, lean_string_cstr(stage), AT_FDCWD, lean_string_cstr(final),
                     RENAME_NOREPLACE) == 0;
}

/* OPR-87: what is at a path, a file's bytes or a folder's names, is on the disk when this returns 1. */
LEAN_EXPORT uint8_t btc_policy_operator_sync_path(b_lean_obj_arg path)
{
    int fd = open(lean_string_cstr(path), O_RDONLY | O_CLOEXEC);
    if (fd < 0)
        return 0;
    int status;
    do {
        status = fsync(fd);
    } while (status < 0 && errno == EINTR);
    close(fd);
    return status == 0;
}

/* The terminal mode a silenced read must give back, and the signals that could end the
   process while the echo is off. */
static struct termios echo_saved;
static volatile sig_atomic_t echo_silenced;
static const int echo_signals[] = { SIGINT, SIGTERM, SIGHUP, SIGQUIT, SIGTSTP };
enum { ECHO_SIGNALS = sizeof(echo_signals) / sizeof(echo_signals[0]) };
static struct sigaction echo_previous[ECHO_SIGNALS];

static int echo_apply(bool silent)
{
    struct termios mode = echo_saved;
    if (silent)
        mode.c_lflag &= ~(tcflag_t)(ECHO | ECHONL);
    int rc;
    do {
        rc = tcsetattr(STDIN_FILENO, TCSANOW, &mode);
    } while (rc < 0 && errno == EINTR);
    return rc;
}

/* Give the terminal its echo back before the signal takes its earlier effect. A stop
   silences the terminal again once the process continues. */
static void echo_on_signal(int number)
{
    int saved = errno;
    if (echo_silenced)
        echo_apply(false);
    if (number == SIGTSTP) {
        raise(SIGSTOP);
        if (echo_silenced)
            echo_apply(true);
    } else {
        for (size_t i = 0; i < ECHO_SIGNALS; ++i)
            if (echo_signals[i] == number)
                sigaction(number, &echo_previous[i], NULL);
        raise(number);
    }
    errno = saved;
}

/* An ignored signal stays ignored. */
static void echo_guard(bool install)
{
    for (size_t i = 0; i < ECHO_SIGNALS; ++i) {
        if (!install) {
            sigaction(echo_signals[i], &echo_previous[i], NULL);
            continue;
        }
        struct sigaction action;
        memset(&action, 0, sizeof action);
        action.sa_handler = echo_on_signal;
        sigemptyset(&action.sa_mask);
        sigaction(echo_signals[i], NULL, &echo_previous[i]);
        if (echo_previous[i].sa_handler != SIG_IGN)
            sigaction(echo_signals[i], &action, NULL);
    }
}

enum { PIN_CAPACITY = 64 };

/* One nonempty line, ending at the first newline even on a pipe. The rest of a line that is too long is
   read too, so that it reaches no later reader. */
static size_t read_pin_line(unsigned char *buffer)
{
    size_t len = 0;
    while (len < PIN_CAPACITY) {
        ssize_t count = read(STDIN_FILENO, buffer + len, 1);
        if (count < 0 && errno == EINTR)
            continue;
        if (count < 0)
            return 0;
        if (count == 0)
            return len;
        if (buffer[len++] == '\n') {
            --len;
            return len && buffer[len - 1] == '\r' ? len - 1 : len;
        }
    }
    for (;;) {
        ssize_t count = read(STDIN_FILENO, buffer, 1);
        if (count < 0 && errno == EINTR)
            continue;
        if (count != 1 || buffer[0] == '\n')
            return 0;
    }
}

static bool prompt_write(const char *text)
{
    size_t left = strlen(text);
    while (left > 0) {
        ssize_t count = write(STDERR_FILENO, text, left);
        if (count < 0 && errno == EINTR)
            continue;
        if (count <= 0)
            return false;
        text += count;
        left -= (size_t)count;
    }
    return true;
}

/* Keep the terminal silent across all requested lines. A prompt is written once it is silent, and
   nothing is read when that write fails. */
static lean_object *read_pins(bool two_lines, const char *prompt)
{
    enum { capacity = 2 * PIN_CAPACITY };
    size_t first = 0, second = 0;
    lean_object *result = NULL;
    unsigned char *buffer = mmap(NULL, capacity, PROT_READ | PROT_WRITE,
                                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buffer == MAP_FAILED)
        return lean_box(0);
    if (mlock(buffer, capacity) != 0) {
        munmap(buffer, capacity);
        return lean_box(0);
    }
    (void)madvise(buffer, capacity, MADV_DONTDUMP);

    bool terminal = isatty(STDIN_FILENO);
    bool echo_changed = false;
    if (terminal) {
        if (tcgetattr(STDIN_FILENO, &echo_saved) != 0)
            goto cleanup;
        echo_guard(true);
        echo_silenced = 1;
        echo_changed = true;
        if (echo_apply(true) != 0)
            goto cleanup;
    }

    if (prompt != NULL && !prompt_write(prompt))
        goto cleanup;
    first = read_pin_line(buffer);
    if (prompt != NULL && !prompt_write("\n"))
        first = 0;
    if (first && two_lines)
        second = read_pin_line(buffer + PIN_CAPACITY);

cleanup:
    if (echo_changed) {
        int rc = echo_apply(false);
        echo_silenced = 0;
        echo_guard(false);
        if (rc != 0)
            first = 0;
    }
    if (first && (!two_lines || second)) {
        lean_object *normal = lean_alloc_sarray(1, first, first);
        memcpy(lean_sarray_cptr(normal), buffer, first);
        result = normal;
        if (two_lines) {
            lean_object *duress = lean_alloc_sarray(1, second, second);
            memcpy(lean_sarray_cptr(duress), buffer + PIN_CAPACITY, second);
            result = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(result, 0, normal);
            lean_ctor_set(result, 1, duress);
        }
    }
    WIPE(buffer, capacity);
    munlock(buffer, capacity);
    munmap(buffer, capacity);
    if (result == NULL)
        return lean_box(0);
    RESULT(some, 1, result);
    return some;
}

LEAN_EXPORT lean_obj_res btc_policy_node_read_secret_line(b_lean_obj_arg prompt)
{
    return read_pins(false, lean_string_cstr(prompt));
}

/* One line of standard input, byte by byte and no further. True for exactly the expected text and
   a newline. The rest of a wrong line is read too, so that it reaches no later reader. */
LEAN_EXPORT uint8_t btc_policy_node_confirm_line(b_lean_obj_arg expected)
{
    const char *text = lean_string_cstr(expected);
    size_t size = strlen(text), at = 0;
    bool same = true;
    for (;;) {
        char byte = 0;
        ssize_t count = read_input(&byte);
        if (count < 0 && errno == EINTR)
            continue;
        if (count != 1)
            return false;
        bool ended = byte == '\n';
        if (!ended)
            same = same && at < size && byte == text[at++];
        WIPE(&byte, 1);
        if (ended)
            return same && at == size;
    }
}

LEAN_EXPORT lean_obj_res btc_policy_node_read_pin_lines(void)
{
    return read_pins(true, NULL);
}

static void locked_buffer_destroy(void *data)
{
    lean_sarray_object *buffer = data;
    size_t size = sizeof(*buffer) + buffer->m_capacity;
    WIPE(buffer, size);
    munmap(buffer, size);
}

static lean_external_class locked_buffer_class = {locked_buffer_destroy, node_key_foreach};

static lean_sarray_object *locked_buffer_new(size_t capacity)
{
    size_t size = sizeof(lean_sarray_object) + capacity;
    lean_sarray_object *buffer = mmap(NULL, size, PROT_READ | PROT_WRITE,
                                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buffer == MAP_FAILED)
        return NULL;
    if (mlock(buffer, size) != 0) {
        munmap(buffer, size);
        return NULL;
    }
    (void)madvise(buffer, size, MADV_DONTDUMP);
    lean_set_non_heap_header_for_big((lean_object *)buffer, LeanScalarArray, 1);
    buffer->m_capacity = capacity;
    return buffer;
}

LEAN_EXPORT lean_obj_res btc_policy_node_locked_allocate(uint32_t size)
{
    if (size > 1048576)
        return lean_box(0);
    lean_sarray_object *buffer = locked_buffer_new(size);
    if (buffer == NULL)
        return lean_box(0);
    buffer->m_size = size;
    RESULT(some, 1, lean_alloc_external(&locked_buffer_class, buffer));
    return some;
}

/* The external handle owns this borrowed non-heap scalar array for the entire callback. */
LEAN_EXPORT lean_obj_res btc_policy_node_locked_view(b_lean_obj_arg value)
{
    return lean_get_external_data(value);
}

LEAN_EXPORT lean_obj_res btc_policy_node_locked_keep(b_lean_obj_arg value)
{
    (void)value;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res btc_policy_node_locked_put(b_lean_obj_arg value, uint32_t offset, uint8_t byte)
{
    lean_sarray_object *buffer = lean_get_external_data(value);
    if (offset < buffer->m_size)
        buffer->m_data[offset] = byte;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res btc_policy_node_locked_copy_from(b_lean_obj_arg value, uint32_t offset,
    b_lean_obj_arg source, size_t start, uint32_t size)
{
    lean_sarray_object *buffer = lean_get_external_data(value);
    size_t available = lean_sarray_size(source);
    if (offset <= buffer->m_size && size <= buffer->m_size - offset &&
        start <= available && size <= available - start)
        memmove(buffer->m_data + offset, lean_sarray_cptr(source) + start, size);
    return lean_box(0);
}

LEAN_EXPORT uint8_t btc_policy_node_link_fill_locked(b_lean_obj_arg handle, b_lean_obj_arg value, uint8_t head)
{
    struct link *link = lean_get_external_data(handle);
    lean_sarray_object *buffer = lean_get_external_data(value);
    size_t at = 0;
    while (at < buffer->m_size) {
        if (!wire_ready(link))
            return 0;
        uint32_t count = head ? 1 : (uint32_t)(buffer->m_size - at);
        ssize_t got = link_read_into(link, buffer->m_data + at, count);
        if (got <= 0)
            return got == 0 ? 2 : 0;
        at += (size_t)got;
        if (head && at >= 4 && memcmp(buffer->m_data + at - 4, "\r\n\r\n", 4) == 0) {
            buffer->m_size = at;
            return 1;
        }
    }
    return head ? 2 : 1;
}

LEAN_EXPORT lean_obj_res btc_policy_node_lock_bytes(b_lean_obj_arg bytes)
{
    size_t size = lean_sarray_size(bytes);
    if (size > 1048576)
        return lean_box(0);
    lean_sarray_object *buffer = locked_buffer_new(size);
    if (buffer == NULL)
        return lean_box(0);
    buffer->m_size = size;
    memcpy(buffer->m_data, lean_sarray_cptr(bytes), size);
    RESULT(some, 1, lean_alloc_external(&locked_buffer_class, buffer));
    return some;
}

LEAN_EXPORT lean_obj_res btc_policy_node_locked_copy(b_lean_obj_arg value)
{
    const lean_sarray_object *buffer = lean_get_external_data(value);
    lean_object *bytes = lean_alloc_sarray(1, buffer->m_size, buffer->m_size);
    memcpy(lean_sarray_cptr(bytes), buffer->m_data, buffer->m_size);
    return bytes;
}

LEAN_EXPORT lean_obj_res btc_policy_node_locked_wipe(b_lean_obj_arg value)
{
    lean_sarray_object *buffer = lean_get_external_data(value);
    WIPE(buffer->m_data, buffer->m_capacity);
    return lean_box(0);
}

LEAN_EXPORT uint8_t btc_policy_node_locked_equal(b_lean_obj_arg left, b_lean_obj_arg right)
{
    const lean_sarray_object *a = lean_get_external_data(left);
    const lean_sarray_object *b = lean_get_external_data(right);
    return a->m_size == b->m_size && CRYPTO_memcmp(a->m_data, b->m_data, a->m_size) == 0;
}

/* One bounded line, with optional echo suppression. The read never takes a subsequent line. */
LEAN_EXPORT lean_obj_res btc_policy_node_read_locked_line(b_lean_obj_arg prompt, uint32_t limit, uint8_t silent)
{
    if (limit > 1048576)
        return lean_box(0);
    lean_sarray_object *buffer = locked_buffer_new((size_t)limit + 2);
    if (buffer == NULL)
        return lean_box(0);
    bool changed = silent && isatty(STDIN_FILENO);
    bool ready = !changed || tcgetattr(STDIN_FILENO, &echo_saved) == 0;
    changed = changed && ready;
    if (changed) {
        echo_guard(true);
        echo_silenced = 1;
        ready = echo_apply(true) == 0;
    }
    ready = ready && prompt_write(lean_string_cstr(prompt));
    size_t at = 0;
    bool overflow = false;
    if (ready) {
        for (;;) {
            unsigned char *next = &buffer->m_data[at];
            ssize_t count = read_input(next);
            if (count < 0 && errno == EINTR)
                continue;
            if (count != 1) {
                ready = false;
                break;
            }
            if (*next == '\n')
                break;
            if (at <= limit)
                ++at;
            else
                overflow = true;
        }
        if (at > 0 && buffer->m_data[at - 1] == '\r')
            --at;
    }
    if (changed) {
        int rc = echo_apply(false);
        echo_silenced = 0;
        echo_guard(false);
        ready = ready && rc == 0 && prompt_write("\n");
    }
    if (!ready || overflow || at > limit) {
        locked_buffer_destroy(buffer);
        return lean_box(0);
    }
    buffer->m_size = at;
    RESULT(some, 1, lean_alloc_external(&locked_buffer_class, buffer));
    return some;
}

LEAN_EXPORT lean_obj_res btc_policy_node_abort_on_panic(void)
{
    lean_set_exit_on_panic(true);
    return lean_box(0);
}

/* A dangling symlink occupies its name too. Inaccessible names are refused. */
LEAN_EXPORT uint8_t btc_policy_node_path_absent(b_lean_obj_arg path)
{
    struct stat info;
    return lstat(lean_string_cstr(path), &info) != 0 && errno == ENOENT;
}
