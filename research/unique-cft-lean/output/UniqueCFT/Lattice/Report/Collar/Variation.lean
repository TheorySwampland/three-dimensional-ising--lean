module

public import UniqueCFT.Lattice.Report.Collar.Prediction
import Mathlib.Tactic.Linarith

/-! Comparison of a conditional discrepancy with the variation paid by
revealing the entire opposite record. All sites refer to the same sample. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : ProbabilityMeasure SpinConfiguration) {X A B C U : Finset Site}

lemma variationOf_self (X A : Finset Site) : variationOf ν X A A = 0 := by
  simp [variationOf]

lemma variationOf_symm (X A B : Finset Site) :
    variationOf ν X A B = variationOf ν X B A := by
  unfold variationOf
  simp_rw [abs_sub_comm (pred ν _ B _) (pred ν _ A _)]

private lemma integrable_difference (x : Pattern X) (A B : Finset Site) :
    Integrable (fun σ => |pred ν x A σ - pred ν x B σ|) ν.toMeasure :=
  ((((pred_local ν x A).mono (Finset.subset_union_left (s₂ := B))).sub
    ((pred_local ν x B).mono Finset.subset_union_right)).abs).integrable ν

lemma variationOf_triangle (X A B C : Finset Site) :
    variationOf ν X A B ≤ variationOf ν X A C + variationOf ν X C B := by
  unfold variationOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [add_comm, ← integral_add (integrable_difference ν x B C) (integrable_difference ν x C A)]
  exact integral_mono (integrable_difference ν x B A)
    ((integrable_difference ν x B C).add (integrable_difference ν x C A)) fun σ =>
      abs_sub_le _ _ _

lemma variationOf_mono (X : Finset Site) (hCA : C ⊆ A) (hAB : A ⊆ B) :
    variationOf ν X C A ≤ variationOf ν X C B := by
  unfold variationOf
  refine Finset.sum_le_sum fun x _ => ?_
  let f := fun σ => if pred ν x C σ ≤ pred ν x A σ then (1 : ℝ) else -1
  have hl : SpinLocal A f := by
    intro σ τ h
    simp only [f, (pred_local ν x A) σ τ h, (pred_local ν x C).mono hCA σ τ h]
  have he : (fun σ => |pred ν x A σ - pred ν x C σ|) =
      fun σ => pred ν x A σ * f σ - pred ν x C σ * f σ := by
    funext σ
    unfold f
    split_ifs with hs
    · rw [abs_of_nonneg (sub_nonneg.mpr hs), mul_one, mul_one]
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hs))]
      ring
  have hi := ((pred_local ν x A).mul hl).integrable ν
  have hj := (((pred_local ν x C).mono hCA).mul hl).integrable ν
  have hk := ((pred_local ν x B).mul (hl.mono hAB)).integrable ν
  rw [he, integral_sub hi hj, ← pred_pair ν x hAB hl, ← integral_sub hk hj]
  apply integral_mono (hk.sub hj) (integrable_difference ν x B C)
  intro σ
  change pred ν x B σ * f σ - pred ν x C σ * f σ ≤ _
  unfold f
  split_ifs
  · simpa only [mul_one] using abs_le.mp (le_refl |pred ν x B σ - pred ν x C σ|) |>.2
  · simp only [mul_neg_one]
    linarith only [neg_le_abs (pred ν x B σ - pred ν x C σ)]

/-- When a larger distant record contains the far test and whatever
extra information is pinned, the original loss costs at most twice
the discrepancy for the larger record and the common pins. -/
theorem loss_le_twice (X : Finset Site) (hc : C ⊆ A) (ha : A ⊆ C ∪ U) (hb : B ⊆ U) :
    loss ν X A B ≤ 2 * loss ν U C X := by
  rw [loss_comm ν U C X, loss, loss, two_mul]
  refine (variationOf_triangle ν X A (A ∪ B) C).trans (add_le_add ?_ ?_)
  · rw [variationOf_symm ν X A C]
    exact variationOf_mono ν X hc ha
  · exact variationOf_mono ν X (hc.trans Finset.subset_union_left)
      (Finset.union_subset ha (hb.trans Finset.subset_union_right))

/-- Append two consecutive pieces of an added layer. -/
lemma loss_union (A X C B : Finset Site) :
    loss ν (X ∪ C) A B ≤ loss ν X A B + loss ν C (A ∪ X) B := by
  rw [loss_comm, loss_comm ν X A B, loss_comm ν C (A ∪ X) B]
  unfold loss
  rw [← Finset.union_assoc]
  exact variationOf_triangle ν B A _ _

/-- Same discrepancy in the raw tables used by the finite report bridge. -/
theorem loss_eq_defect (X A B : Finset Site) (r : Pattern A → Law (Pattern X))
    (hr : ∀ a x, (r a).mass x = cond ν x a) :
    loss ν X A B =
      defect (fun x a b => triple ν x a b) r (fun a b => pair ν B A b a) := by
  rw [loss_eq_sum, defect]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [hr]

end UniqueCFT.Report.Collar
end
