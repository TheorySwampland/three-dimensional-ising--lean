module

public import UniqueCFT.Lattice.Cluster.CurrentMask
public import UniqueCFT.Lattice.Mixing.Expansion

/-!
# Coupling a sourceless current to free random-cluster bonds

The completed support is the union of the current support with independent
Bernoulli bonds of parameters 1 - exp(-J). Its law is characterized by the
events that all open edges lie in a prescribed subset. On these events both
expansions reduce to the same partition function with masked couplings.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Unnormalized mass of a completed current support. -/
def currentCompletion (D : Finset V) (B : Finset E) : ℝ :=
  ∑ n : State E, g.mass D 0 n *
    ∑ T ∈ (g.edges D).powerset,
      if occupied n ∪ T = B then currentNoise g (g.edges D) T else 0

omit [Fintype E] in
private theorem subset_filter {S A : Finset E} (hA : A ⊆ S) :
    S.powerset.filter (· ⊆ A) = A.powerset := by
  ext B
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.trans hA, h⟩⟩

private theorem currentCompletion_sum_subsets {D : Finset V} {A : Finset E}
    (hA : A ⊆ g.edges D) :
    (∑ B ∈ A.powerset, currentCompletion g D B) =
      (currentMask g A).Z D 0 * ∏ e ∈ g.edges D \ A, Real.exp (-g.coupling e) := by
  unfold currentCompletion Graph.Z
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm, currentMask_mass]
  simp only [Finset.sum_ite_eq, Finset.mem_powerset, Finset.union_subset_iff]
  by_cases h : occupied n ⊆ A
  · simp only [h, true_and, ↓reduceIte]
    rw [← Finset.sum_filter, subset_filter hA, currentNoise_sum_subsets g hA]
  · simp [h]

private theorem fkMass_sum_subsets {D : Finset V} {A : Finset E}
    (hA : A ⊆ g.edges D) :
    (∑ B ∈ A.powerset, fkMass g D B) =
      (currentMask g A).Z D 0 * ∏ e ∈ g.edges D \ A, Real.exp (-g.coupling e) := by
  have hd : (currentMask g A).edges D = g.edges D := rfl
  rw [← fkMass_sum, hd, Finset.sum_mul, ← subset_filter hA, Finset.sum_filter]
  exact Finset.sum_congr rfl fun B hB =>
    (currentMask_fkMass g (Finset.mem_powerset.mp hB) A).symm

/-- Completing the occupied edges gives exactly the free random-cluster law. -/
theorem currentCompletion_eq_fkMass {D : Finset V} {B : Finset E}
    (hB : B ⊆ g.edges D) : currentCompletion g D B = fkMass g D B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    have h := (currentCompletion_sum_subsets g hB).trans (fkMass_sum_subsets g hB).symm
    have hb : B ∈ B.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    rw [← Finset.add_sum_erase _ _ hb, ← Finset.add_sum_erase _ (fkMass g D) hb] at h
    have he : (∑ A ∈ B.powerset.erase B, currentCompletion g D A) =
        ∑ A ∈ B.powerset.erase B, fkMass g D A := by
      refine Finset.sum_congr rfl fun A ha => ?_
      obtain ⟨hne, ham⟩ := Finset.mem_erase.mp ha
      have hab := Finset.mem_powerset.mp ham
      exact ih A (Finset.ssubset_iff_subset_ne.mpr ⟨hab, hne⟩) (hab.trans hB)
    rw [he] at h
    exact add_right_cancel h

/-- The coupling identity for an arbitrary observable of the completed edge set. -/
theorem currentCompletion_test (D : Finset V) (F : Finset E → ℝ) :
    (∑ n : State E, g.mass D 0 n *
      ∑ T ∈ (g.edges D).powerset, currentNoise g (g.edges D) T * F (occupied n ∪ T)) =
      ∑ B ∈ (g.edges D).powerset, fkMass g D B * F B := by
  have h : (∑ B ∈ (g.edges D).powerset, fkMass g D B * F B) =
      ∑ B ∈ (g.edges D).powerset, currentCompletion g D B * F B := by
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [currentCompletion_eq_fkMass g (Finset.mem_powerset.mp hB)]
  rw [h]
  simp only [currentCompletion, Finset.sum_mul, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  by_cases hn : occupied n ⊆ g.edges D
  · refine congrArg (_ * ·) (Finset.sum_congr rfl fun T hT => ?_)
    have hm := Finset.mem_powerset.mpr (Finset.union_subset hn (Finset.mem_powerset.mp hT))
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, hm, ↓reduceIte]
  · simp [Graph.mass, Graph.weight, hn]

/-- Stochastic domination holds for every increasing observable, without
a positivity assumption on its values. -/
theorem current_le_fk (D : Finset V) {F : Finset E → ℝ} (hF : Monotone F) :
    (∑ n : State E, g.mass D 0 n * F (occupied n)) ≤
      ∑ B ∈ (g.edges D).powerset, fkMass g D B * F B := by
  rw [← currentCompletion_test]
  refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (g.mass_nonneg D 0 n)
  calc
    _ = (∑ T ∈ (g.edges D).powerset, currentNoise g (g.edges D) T) * F (occupied n) := by
      rw [currentNoise_sum, one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
        (hF Finset.subset_union_left) (currentNoise_nonneg g _ _)

/-- A current connection to a set, in particular a mirror, costs at most
the corresponding free random-cluster connection probability. -/
theorem currentConnection_le_fkConnection (D U W : Finset V) :
    (∑ n : State E, g.mass D 0 n * (if fkConnects g U W (occupied n) then 1 else 0)) ≤
      g.Z D 0 * fkConnection g D U W := by
  rw [fkConnection, mul_div_cancel₀ _ (g.Z_pos D).ne']
  let F : Finset E → ℝ := fun B => if fkConnects g U W B then 1 else 0
  have hF : Monotone F := by
    intro A B hab
    by_cases h : fkConnects g U W A
    · simp [F, h, fkConnects_mono g U W hab h]
    · simp only [F, h, ↓reduceIte]
      split <;> norm_num
  simpa only [F, mul_ite, mul_zero, mul_one] using current_le_fk g D hF

end UniqueCFT.Mixing

end
