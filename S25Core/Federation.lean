prelude
import S25Core.Node

namespace S25

structure Authority where
  signingMessage : Digest
  inputIdx : Nat
  descriptorSigner : Digest
  deriving DecidableEq, BEq, Repr

def PartialRow.authority (row : PartialRow) : Authority :=
  ⟨row.share.signingMessage, row.share.inputIdx, row.share.signer⟩

structure Frame where
  peer : NodeId
  recipient : NodeId
  carrier : Request ⊕ PartialMessage
  deriving DecidableEq, BEq, Repr

structure Federation where
  states : List (NodeId × NodeState)
  exposedAuthority : List Authority := []
  handoffs : List (NodeId × Finalized) := []
  extractedKeys : List Digest := []
  inTransit : List Frame := []
  observations : List (NodeId × PublicObs) := []
  crossedCutoff : Bool := false
  deriving DecidableEq, BEq, Repr

structure FederationConfig where
  policy : Policy
  nodes : List Config
  membership : nodes.map Config.member = policy.members
  sealed : ∀ c ∈ nodes, c.policy = policy

inductive FederationAction where
  | attempt (node : NodeId) (env : StepEnv) (action : Action)
  | deliver (index : Nat) (header : ChannelHeader) (token : SpendToken) (env : StepEnv)
  | extract (signer : Digest)
  deriving DecidableEq, BEq, Repr

namespace Federation

def initial (cfg : FederationConfig) : Federation :=
  { states := cfg.nodes.map (fun c => (c.member.node, Node.initial c)) }

def lookup (world : Federation) (node : NodeId) : Option NodeState :=
  (world.states.find? (fun p => p.1 == node)).map Prod.snd

def addAuthority (log : List Authority) (key : Authority) : List Authority :=
  if log.contains key then log else log ++ [key]

def collect (world : Federation) (node : NodeId) (result : StepResult) : Federation :=
  let exposed := result.effects.foldl (fun log e =>
    match e with | .authority row => addAuthority log row.authority | _ => log) world.exposedAuthority
  let outgoing := result.effects.filterMap (fun e => match e with
    | .relay recipient req _ =>
      if result.obs.transport == .sent then some (⟨node, recipient, .inl req⟩ : Frame) else none
    | .wirePartial recipient msg .sent => some ⟨node, recipient, .inr msg⟩
    | _ => none)
  let handed := result.effects.filterMap (fun e => match e with
    | .handoff _ tx _ => some (node, tx)
    | _ => none)
  { world with
    exposedAuthority := exposed
    handoffs := world.handoffs ++ handed
    inTransit := world.inTransit ++ outgoing
    observations := world.observations ++ [(node, result.obs)]
    states := world.states.map (fun p => if p.1 == node then (node, result.state) else p) }

def applyNode (cfg : FederationConfig) (world : Federation) (node : NodeId)
    (env : StepEnv) (action : Action) : Federation := Id.run do
  let some config := cfg.nodes.find? (fun c => c.member.node == node) | return world
  let some state := world.lookup node | return world
  let result := Node.step config state env action
  let beforeTime := (env.effective state).nowEff
  let afterTime := (env.registrationSample result.state).nowEff
  let crossed := world.crossedCutoff || state.cutoff beforeTime || result.state.cutoff afterTime
  return { world.collect node result with crossedCutoff := crossed }

def step (cfg : FederationConfig) (world : Federation) : FederationAction → Federation
  | .attempt node env action => world.applyNode cfg node env action
  | .deliver index header token env =>
    match world.inTransit[index]? with
    | none => world
    | some frame =>
      let next := { world with inTransit := world.inTransit.eraseIdx index }
      let channel := { header with peer := frame.peer, authOk := true }
      let action := match frame.carrier with
        | .inl request => Action.receiveRelay channel request token
        | .inr msg => Action.receivePartial channel msg
      next.applyNode cfg frame.recipient env action
  | .extract key =>
    if !cfg.policy.members.any (fun m => m.signer == key) || world.extractedKeys.contains key ||
        world.extractedKeys.length + 1 ≥ cfg.policy.threshold then world
    else { world with extractedKeys := world.extractedKeys ++ [key] }

def run (cfg : FederationConfig) (actions : List FederationAction) : Federation :=
  actions.foldl (step cfg) (initial cfg)

end Federation
end S25
