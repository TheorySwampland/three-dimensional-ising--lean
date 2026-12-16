module

public import UniqueCFT.Lattice.Erasure.Residual

/-!
# Forcing the receiver set in the residual graph

The sitewise penalty is modular, so the residual law remains positively
associated. Forcing the entire receiver into the disagreement sector
and imposing internal alignment thus increases the hit probability.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open UniqueCFT.Mixing UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (D : Finset V) (k : V → ℝ)

theorem residual_lattice (S T : Finset V) :
    residual g D k S * residual g D k T ≤ residual g D k (S ∩ T) * residual g D k (S ∪ T) := by
  let p (U : Finset V) := Real.exp (-2 * ∑ v ∈ D \ U, k v)
  have he (U : Finset V) :
      residual g D k U = p U * sectorWeight (doubled g) (doubled g) D ∅ ∅ U := by
    simp only [residual, p, sectorWeight, Finset.union_empty, mul_assoc]
  have hm : p S * p T = p (S ∩ T) * p (S ∪ T) := by
    unfold p
    rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
    have h : (∑ v ∈ D \ S ∪ D \ T, k v) + (∑ v ∈ (D \ S) ∩ (D \ T), k v) =
        (∑ v ∈ D \ S, k v) + (∑ v ∈ D \ T, k v) := Finset.sum_union_inter
    rw [← Finset.sdiff_union_distrib,
      show D \ S ∪ D \ T = D \ (S ∩ T) by ext; simp; tauto] at h
    rw [h]
  simp only [he]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (p (S ∩ T)), hm]
  exact mul_le_mul_of_nonneg_left (sectorWeight_lattice _ _ _ _ _ _ _)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem pinnedResidual_eq (J S : Finset V) :
    pinnedResidual g D k J S = residual g D k S * wireTilt (doubled g) ∅ J S := by
  simp only [pinnedResidual, residual, wireTilt, Finset.empty_union]
  split
  · have hn := (doubled g).Z_pos S
    field_simp
  · rw [mul_zero]

theorem residualSum_le_pinned (x : V) {J : Finset V} (hj : J ⊆ D) :
    residualSum g D k x J / (∑ S ∈ D.powerset, residual g D k S) ≤
      pinnedSum g D k x J / (∑ S ∈ D.powerset, pinnedResidual g D k J S) := by
  let F (S : Finset V) := if x ∈ S then fkConnection (doubled g) S {x} J else 0
  have hf : 0 ≤ F := by
    intro S
    by_cases h : x ∈ S
    · exact (fkConnection_nonneg _ _ _ _).trans_eq (ite_eq_left h).symm
    · exact le_of_eq (ite_eq_right h).symm
  have hm : Monotone F := by
    intro S T h
    by_cases hx : x ∈ S
    · simpa only [F, hx, h hx, ↓reduceIte] using fkConnection_mono (doubled g) h {x} J
    · exact (ite_eq_right hx).trans_le (hf T)
  have hn := residual_sum_pos g D k
  apply (div_le_div_iff₀ hn (pinnedResidual_sum_pos g D k hj)).mpr
  have h := powerset_positive D (residual g D k) F (wireTilt (doubled g) ∅ J)
    (fun S => (residual_pos g D k S).le) (residual_lattice g D k)
    hf (wireTilt_nonneg _ _ _) hm (wireTilt_mono _ _ _)
  simp only [← pinnedResidual_eq] at h
  refine h.trans ?_
  rw [mul_comm (pinnedSum _ _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ hn.le
  refine Finset.sum_le_sum fun S _ => ?_
  rw [mul_comm (F S), ← mul_assoc, ← pinnedResidual_eq]
  apply mul_le_mul_of_nonneg_left _ (pinnedResidual_nonneg g D k J S)
  by_cases hx : x ∈ S
  · simpa only [F, hx, ↓reduceIte] using fkConnection_le_wired (doubled g) S {x} J
  · simp [F, hx]

end UniqueCFT.Erasure

end
