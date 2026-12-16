module

public import UniqueCFT.Lattice.Mixing.Replica
public import UniqueCFT.Lattice.Mixing.ReplicaPair
import UniqueCFT.Lattice.Mixing.Flip

/-!
# The agreement-sector expansion for wired replicas

When both replicas agree at the terminals, those terminals must lie in
the agreement sector. Their common wired spin test is then independent
of all spins in the disagreement sector.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open Graph UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {D U W : Finset V}

omit [Fintype V] in
private theorem agree_wired {σ τ : V → Bool} (h : ∀ v ∈ U ∪ W, σ v = τ v) :
    fkWired U W σ ↔ fkWired U W τ := by
  have he (S : Finset V) (hs : S ⊆ U ∪ W) :
      (∀ x ∈ S, ∀ y ∈ S, σ x = σ y) ↔ (∀ x ∈ S, ∀ y ∈ S, τ x = τ y) := by
    refine forall_congr' fun x => forall_congr' fun hx =>
      forall_congr' fun y => forall_congr' fun hy => ?_
    rw [h x (hs hx), h y (hs hy)]
  exact and_congr (he U Finset.subset_union_left) (he W Finset.subset_union_right)

omit [Fintype V] in
private theorem merge_wired (S : Finset V) (σ τ : V → Bool) :
    (fkWired U W (merge S σ τ) ∧ fkWired U W (merge S σ (fun v => !τ v)) ∧
      (∀ v ∈ U ∪ W, merge S σ τ v = merge S σ (fun x => !τ x) v)) ↔
      U ∪ W ⊆ S ∧ fkWired U W σ := by
  have he : (∀ v ∈ U ∪ W, merge S σ τ v = merge S σ (fun x => !τ x) v) ↔ U ∪ W ⊆ S := by
    constructor
    · intro h v hv
      by_contra hn
      have hi := h v hv
      cases h' : τ v <;> simp [merge, hn, h'] at hi
    · intro h v hv
      simp [merge, h hv]
  rw [he]
  by_cases hs : U ∪ W ⊆ S
  · have hf (ρ : V → Bool) : fkWired U W (merge S σ ρ) ↔ fkWired U W σ :=
      agree_wired (fun _ hv => ite_eq_left (hs hv))
    simp [hs, hf]
  · simp [hs]

/-- Summation over the agreement sectors containing the terminals
computes the common wired spin test in the two original replicas. -/
theorem replicaWiredTest_expansion (g : Graph V E) (D : Finset V)
    (hs : U ∪ W ⊆ D) (F : (V → Bool) → ℝ)
    (hF : ∀ σ τ, (∀ v ∈ U ∪ W, σ v = τ v) → F σ = F τ) :
    (∑ S ∈ D.powerset, if U ∪ W ⊆ S then
      spinAvg (fun σ => (doubled g).fieldWeight S 0 1 0 σ * (if fkWired U W σ then F σ else 0)) *
        (doubled g).Z (D \ S) 0 else 0) =
      2 ^ D.card * replicaWiredTest g D U W F := by
  let K (σ τ : V → Bool) :=
    if fkWired U W σ ∧ fkWired U W τ ∧ (∀ v ∈ U ∪ W, σ v = τ v) then F σ else 0
  have hK (σ τ τ' : V → Bool) (h : ∀ v ∈ D, τ v = τ' v) : K σ τ = K σ τ' := by
    have h' (v : V) (hv : v ∈ U ∪ W) := h v (hs hv)
    have he : (∀ v ∈ U ∪ W, σ v = τ v) ↔ (∀ v ∈ U ∪ W, σ v = τ' v) :=
      forall_congr' fun v => forall_congr' fun hv => by rw [h' v hv]
    simp only [K, he, agree_wired h']
  have he := replica_expansion_of_local_right g D K hK
  simp only [weight_eq] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [K, merge_wired]
  by_cases hu : U ∪ W ⊆ S
  · rw [ite_eq_left hu, ← zeroPartition (doubled g) 0 (D \ S), ← spinAvg_mul_right]
    refine congrArg spinAvg (funext fun σ => ?_)
    rw [← spinAvg_mul_left]
    refine congrArg spinAvg (funext fun τ => ?_)
    rw [hF (merge S σ τ) σ (fun _ hv => ite_eq_left (hu hv))]
    simp only [hu, true_and]
    ring
  · simp [hu, spinAvg]

end UniqueCFT.Mixing

end
