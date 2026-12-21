import Node.Secret

namespace Node.Lifecycle

open Secret (ConfigFile)

inductive Error where
  | attributes
  | generation
  deriving BEq

def Error.diagnostic : Error → UInt32 × String
  | .attributes => (122, "configuration extended attributes are unavailable")
  | .generation => (123, "configuration generation has already run")

@[extern "btc_policy_node_xattr_create"]
private opaque createAttribute (file : @& ConfigFile) (generation : Bool) : BaseIO UInt8 := pure 2

@[extern "btc_policy_node_xattr_read"]
private opaque readAttribute (file : @& ConfigFile) (generation : Bool) : BaseIO UInt8 := pure 3

@[extern "btc_policy_node_latch_sync"]
private opaque syncLatch (file : @& ConfigFile) : BaseIO Bool := pure false

structure Loaded where
  private mk ::
  file : ConfigFile
  locked : Bool
  private claimed : IO.Ref Bool

def Loaded.generationClaimed (loaded : Loaded) : BaseIO Bool := loaded.claimed.get

/-- Create-only initialization cannot clear a latch written by another process. -/
def load (file : ConfigFile) : BaseIO (Except Error Loaded) := do
  if (← createAttribute file false) > 1 then return .error .attributes
  let latch ← readAttribute file false
  unless latch == 1 || latch == 2 do return .error .attributes
  return .ok ⟨file, latch == 2, ← IO.mkRef false⟩

/-- Refuses an inode that has already started a guardian early, before the start contacts its
    backend or binds its listener. It decides nothing: the create-only claim after the bind still
    decides the race between first starts (`MAN-36`). -/
def Loaded.checkFresh (loaded : Loaded) : BaseIO (Except Error Unit) := do
  match ← readAttribute loaded.file true with
  | 0 => return .ok ()
  | 1 | 2 => return .error .generation
  | _ => return .error .attributes

def Loaded.claim (loaded : Loaded) : BaseIO (Except Error Unit) := do
  match ← createAttribute loaded.file true with
  | 0 =>
    loaded.claimed.set true
    return .ok ()
  | 1 => return .error .generation
  | _ => return .error .attributes

def Loaded.persistLatch (loaded : Loaded) : BaseIO Bool :=
  syncLatch loaded.file

end Node.Lifecycle
