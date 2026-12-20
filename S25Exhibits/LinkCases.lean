prelude
import S25Exhibits.CarrierCases

namespace S25.Exhibits

/-- `NCH-44`: node 1 admits a relay or a partial from node 2 only on a link the manifest admits
    for that sender. On routable endpoints that is TLS ending at node 1's pinned endpoint with a
    certificate bound to node 2's sealed channel key; on loopback endpoints it is loopback. A
    connection the manifest does not pin is dropped before anything is read, on a poisoned node
    too. A member's connection naming another member as sender is refused at the sender check,
    and on a poisoned node it gets the poison answer like any other. -/
def linkIdentity : Bool :=
  let routable := config false {} .routable
  let nonmemberPin : Config := {
    routable with
    policy := { routable.policy with transport := .routable (⟨6, 26, [106]⟩ :: pins) }
    valid := routable.valid
    membership := routable.membership
  }
  let loopback := config false
  let relay (cfg : Config) (s : NodeState) (link : Link) :=
    Node.step cfg s { timeEnv 100 5 with link } (.receiveRelay (channelHeader 2 80 100) (.spend spend) (token 80 .channel))
  let partialFrom (cfg : Config) (link : Link) :=
    Node.step cfg (Node.initial cfg) { timeEnv 100 5 with link }
      (.receivePartial (channelHeader 2 81 100) ⟨wallet, hotId, 0, 0, true, 0, 2, []⟩)
  let inert (cfg : Config) (result : StepResult) :=
    result.effects.isEmpty && result.state == Node.initial cfg
  let dropped (cfg : Config) (result : StepResult) := replyIs result 0 .drop && inert cfg result
  let otherSender (cfg : Config) (result : StepResult) :=
    replyIs result 400 (.rejected .UNKNOWN_SENDER) && inert cfg result
  let admitted (result : StepResult) := result.obs.status != 0 && result.state.channelReplay.length == 1
  let fresh (cfg : Config) (link : Link) := relay cfg (Node.initial cfg) link
  let poisoned := (Node.step routable (Node.initial routable) (timeEnv 100 5) .poisonLatch).state
  let silenced := relay routable poisoned (.mutualTls 101 99)
  let answered := relay routable poisoned (.mutualTls 101 23)
  admitted (fresh routable (.mutualTls 101 22)) &&
    otherSender routable (fresh routable (.mutualTls 101 23)) &&
    dropped routable (fresh routable (.mutualTls 102 22)) &&
    dropped routable (fresh routable (.mutualTls 101 99)) &&
    dropped nonmemberPin (fresh nonmemberPin (.mutualTls 101 26)) &&
    dropped routable (fresh routable .loopback) &&
    admitted (partialFrom routable (.mutualTls 101 22)) &&
    otherSender routable (partialFrom routable (.mutualTls 101 23)) &&
    dropped routable (partialFrom routable (.mutualTls 101 99)) &&
    admitted (fresh loopback .loopback) &&
    dropped loopback (fresh loopback (.mutualTls 101 22)) &&
    replyIs silenced 0 .drop && silenced.effects.isEmpty && silenced.state == poisoned &&
    replyIs answered 500 (.error .integrity (some "channel task failed unexpectedly")) && answered.effects.isEmpty && answered.state == poisoned

end S25.Exhibits
