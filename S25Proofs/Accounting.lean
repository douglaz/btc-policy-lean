prelude
import S25Proofs.Composed

namespace S25

def contribution (included : NodeId → (Digest × Nat) → Bool) (node : NodeId) (member : Digest × Nat) : Nat :=
  if included node member then member.2 else 0

def countNodes (included : NodeId → (Digest × Nat) → Bool) (nodes : List NodeId) (id : Digest × Nat) : Nat :=
  (nodes.filter (fun node => included node id)).length

theorem sumPointwise (items : List α) (f g : α → Nat)
    (bounded : ∀ item ∈ items, f item ≤ g item) :
    (items.map f).sum ≤ (items.map g).sum := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have head := bounded _ (List.mem_cons_self ..)
    have tail := ih (fun x member => bounded _ (List.mem_cons_of_mem _ member))
    omega

theorem sumDistributes (items : List α) (f g : α → Nat) :
    (items.map (fun a => f a + g a)).sum = (items.map f).sum + (items.map g).sum := by
  induction items with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sumFactor (items : List α) (f : α → Nat) (q : Nat) :
    (items.map (fun a => q * f a)).sum = q * (items.map f).sum := by
  induction items with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.mul_add]

theorem countNodesCons (included : NodeId → (Digest × Nat) → Bool) (node : NodeId) (nodes : List NodeId)
    (member : Digest × Nat) :
    countNodes included (node :: nodes) member * member.2 =
      contribution included node member + countNodes included nodes member * member.2 := by
  cases count : included node member <;>
    simp [countNodes, contribution, count, Nat.add_mul, Nat.add_comm]

theorem doubleCount (included : NodeId → (Digest × Nat) → Bool) (nodes : List NodeId) (cohort : List (Digest × Nat)) :
    (nodes.map (fun node => (cohort.map (contribution included node)).sum)).sum =
      (cohort.map (fun member => countNodes included nodes member * member.2)).sum := by
  induction nodes with
  | nil =>
    induction cohort with
    | nil => simp
    | cons a rest ih => simp [countNodes] at ih ⊢; exact ih
  | cons node rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, countNodesCons, sumDistributes]

theorem sumConstant (items : List α) (k : Nat) :
    (items.map (fun _ => k)).sum = items.length * k := by
  induction items with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem countTimesOutflowLe (included : NodeId → (Digest × Nat) → Bool)
    (nodes : List NodeId) (cohort : List (Digest × Nat)) (q localCap : Nat)
    (observed : ∀ member ∈ cohort, q ≤ countNodes included nodes member)
    (localBound : ∀ node ∈ nodes, (cohort.map (contribution included node)).sum ≤ localCap) :
    q * (cohort.map Prod.snd).sum ≤ nodes.length * localCap := by
  have totals := sumPointwise cohort (fun p => q * p.2)
    (fun p => countNodes included nodes p * p.2)
    (fun p member => Nat.mul_le_mul_right _ (observed p member))
  have byNode := sumPointwise nodes (fun node => (cohort.map (contribution included node)).sum)
    (fun _ => localCap) localBound
  rw [sumFactor] at totals
  rw [sumConstant, doubleCount] at byNode
  exact Nat.le_trans totals byNode

theorem composedHotBoundFromLocalAccounting (cfg : FederationConfig) (trace : List FederationAction)
    (nodes : List NodeId) (cohort : List (Digest × Nat)) (clock : NodeId → Nat) (q : Nat)
    (supported : ∀ id ∈ cohort, q ≤ countNodes
      (chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock) nodes id)
    (localBound : ∀ node ∈ nodes,
      (cohort.map (contribution (chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock) node)).sum ≤
        cfg.policy.hotMaxWindow) :
    q * (cohort.map Prod.snd).sum ≤ nodes.length * cfg.policy.hotMaxWindow :=
  countTimesOutflowLe _ nodes cohort q cfg.policy.hotMaxWindow supported localBound

end S25
