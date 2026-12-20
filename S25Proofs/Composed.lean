prelude
import S25Proofs.Safety

namespace S25

theorem nodeStepKeepsExposure (cfg : FederationConfig) (w : Federation) (node : NodeId)
    (env : StepEnv) (action : Action) (key : Authority) (member : key ∈ w.exposedAuthority) :
    key ∈ (w.applyNode cfg node env action).exposedAuthority := by
  cases config : cfg.nodes.find? (fun c => c.member.node == node) <;>
    cases state : w.lookup node <;> simp [Federation.applyNode, config, state]
  all_goals first | exact member | exact collectKeepsAuthority w node _ key member

theorem federationStepKeepsExposure (cfg : FederationConfig) (w : Federation)
    (action : FederationAction) (key : Authority) (member : key ∈ w.exposedAuthority) :
    key ∈ (w.step cfg action).exposedAuthority := by
  cases action with
  | attempt node env action => exact nodeStepKeepsExposure cfg w node env action key member
  | deliver index header token env =>
    simp only [Federation.step]
    split
    · exact member
    · exact nodeStepKeepsExposure cfg _ _ _ _ _ member
  | extract signer =>
    simp only [Federation.step]
    split <;> exact member

theorem applyNodeKeepsExtracted (cfg : FederationConfig) (w : Federation) (node : NodeId)
    (env : StepEnv) (action : Action) :
    (w.applyNode cfg node env action).extractedKeys = w.extractedKeys := by
  cases config : cfg.nodes.find? (fun c => c.member.node == node) <;>
    cases state : w.lookup node <;> simp [Federation.applyNode, Federation.collect, config, state]

theorem stepExtractedBelow (cfg : FederationConfig) (w : Federation) (action : FederationAction)
    (bounded : w.extractedKeys.length < cfg.policy.threshold) :
    (w.step cfg action).extractedKeys.length < cfg.policy.threshold := by
  cases action with
  | attempt =>
    simp only [Federation.step, applyNodeKeepsExtracted]
    exact bounded
  | deliver =>
    simp only [Federation.step]
    split
    · exact bounded
    · simpa only [applyNodeKeepsExtracted] using bounded
  | extract signer =>
    simp only [Federation.step]
    split
    · exact bounded
    · simp_all

theorem foldExtractedBelow (cfg : FederationConfig) (actions : List FederationAction)
    (w : Federation) (bounded : w.extractedKeys.length < cfg.policy.threshold) :
    (actions.foldl (Federation.step cfg) w).extractedKeys.length < cfg.policy.threshold := by
  induction actions generalizing w with
  | nil => exact bounded
  | cons action rest ih =>
    exact ih _ (stepExtractedBelow cfg w action bounded)

theorem extractedBelow (cfg : FederationConfig) (actions : List FederationAction)
    (positive : 0 < cfg.policy.threshold) :
    (Federation.run cfg actions).extractedKeys.length < cfg.policy.threshold :=
  foldExtractedBelow cfg actions (Federation.initial cfg) positive

theorem distinctSubsetLength (keys available : List Digest) (nodup : keys.Nodup)
    (subset : keys ⊆ available) : keys.length ≤ available.length := by
  induction keys generalizing available with
  | nil => simp
  | cons first rest ih =>
    have h := List.nodup_cons.mp nodup
    have present : first ∈ available := subset (List.mem_cons_self ..)
    have remaining : rest ⊆ available.erase first := by
      intro key member
      have different : key ≠ first := by
        intro eq
        exact h.1 (eq ▸ member)
      exact (List.mem_erase_of_ne different).mpr (subset (List.mem_cons_of_mem first member))
    have small := ih _ h.2 remaining
    rw [List.length_erase_of_mem present] at small
    have nonempty := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

theorem noThresholdWithoutMatchingHonestAuthority (cfg : FederationConfig)
    (schedule : List FederationAction) (message : Digest) (index : Nat) (signers : List Digest)
    (positive : 0 < cfg.policy.threshold) (nodup : signers.Nodup)
    (noAuthority : ∀ signer ∈ signers,
      Authority.mk message index signer ∉ (Federation.run cfg schedule).exposedAuthority)
    (counted : ∀ signer ∈ signers, countedSigner (Federation.run cfg schedule) message index signer) :
    signers.length < cfg.policy.threshold := by
  apply Nat.lt_of_le_of_lt _ (extractedBelow cfg schedule positive)
  apply distinctSubsetLength _ _ nodup
  intro signer member
  cases counted signer member with
  | inl extracted => exact extracted
  | inr exposed => exact False.elim (noAuthority signer member exposed)

end S25
