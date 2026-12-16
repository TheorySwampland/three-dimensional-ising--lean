module

public import UniqueCFT.Lattice.Report.Collar.Response
public import UniqueCFT.Entropy.Transfer.Observation
import Mathlib.Tactic.Ring

/-! The second moment of the exact microscopic density is a joint
expectation. The drop from deleting one record is controlled by the
conditional variation of that record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open Entropy.Transfer (integral_test)

variable (ν : CriticalState) {S T A B : Finset Site}

/-- The microscopic energy is the expectation of the density on one
critical copy, while its defining square uses independent copies. -/
theorem microscopicEnergy_eq (S T : Finset Site) :
    microscopicEnergy ν S T =
      ∫ σ, Report.kernel ν S T (readPattern S σ, readPattern T σ) ∂ν.val.toMeasure := by
  rw [integral_test ν.val S T (fun a b => Report.kernel ν S T (a,b)), microscopicEnergy,
    Law.energy, Law.mean, Fintype.sum_prod_type, ← kernel_weighted ν S T]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    by rw [sq, ← mul_assoc]; rfl

lemma kernel_comm (x : Pattern S) (y : Pattern T) :
    Report.kernel ν S T (x,y) = Report.kernel ν T S (y,x) := by
  simp only [Report.kernel, pair]
  rw [Set.inter_comm, mul_comm]

lemma microscopicEnergy_comm (S T : Finset Site) :
    microscopicEnergy ν S T = microscopicEnergy ν T S := by
  rw [microscopicEnergy_eq, microscopicEnergy_eq]
  exact integral_congr_ae (ae_of_all _ fun _ => kernel_comm ν _ _)

private lemma as_predictions (S T : Finset Site) :
    microscopicEnergy ν S T =
      ∑ y : Pattern T, ∫ σ, pred ν.val y S σ *
        Report.kernel ν S T (readPattern S σ, y) ∂ν.val.toMeasure := by
  rw [microscopicEnergy_eq, integral_test ν.val S T (fun x y => Report.kernel ν S T (x,y)),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Eq.trans ?_ (micro_mean ν S (fun x => cond ν.val y x * Report.kernel ν S T (x,y)))
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = ν.val.toMeasure.real (cylinder x) *
    (cond ν.val y x * Report.kernel ν S T (x,y))
  rw [cond, ← mul_assoc, mul_div_cancel₀ _ (pattern_positive ν x).ne', pair, pair,
    Set.inter_comm]

private lemma pred_kernel (x : Pattern S) (y : Pattern T) :
    Report.kernel ν S T (x,y) = cond ν.val y x / (microscopic ν T).mass y := by
  simp only [Report.kernel, cond, div_div, pair]
  rw [Set.inter_comm]
  rfl

/-- Only a bound on the original, larger record is required. -/
theorem microscopicEnergy_sub_le (ha : A ⊆ S) (T : Finset Site) {C : ℝ}
    (hc : ∀ z, |Report.kernel ν S T z| ≤ C) :
    microscopicEnergy ν S T - microscopicEnergy ν A T ≤
      C * loss ν.val (S \ A) A T := by
  have he : A ∪ (S \ A) = S := by
    ext i
    simp
    exact fun h => ha h
  rw [loss_comm, loss, he, variationOf, as_predictions, as_predictions,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  let W (U : Finset Site) (σ : SpinConfiguration) :=
    Report.kernel ν U T (readPattern U σ, y)
  have hw (U : Finset Site) : SpinLocal U (W U) := by
    intro σ τ h
    exact congrArg (fun a => Report.kernel ν U T (a,y)) (funext fun i => h _ i.property)
  have he' (σ : SpinConfiguration) : pred ν.val y S σ * W A σ =
      pred ν.val y A σ * W S σ := by
    simp only [W, pred_kernel, pred]
    ring
  have hi := (pred_local ν.val y S).mul (hw S)
  have hj := ((pred_local ν.val y A).mono ha).mul (hw S)
  have hk := (pred_local ν.val y S).sub ((pred_local ν.val y A).mono ha)
  change (∫ σ, pred ν.val y S σ * W S σ ∂ν.val.toMeasure) -
    (∫ σ, pred ν.val y A σ * W A σ ∂ν.val.toMeasure) ≤ _
  rw [← pred_pair ν.val y ha (hw A)]
  simp_rw [he']
  rw [← integral_sub (hi.integrable ν.val) (hj.integrable ν.val), ← integral_const_mul]
  refine integral_mono ((hi.sub hj).integrable ν.val)
    ((hk.abs.integrable ν.val).const_mul _) fun σ => ?_
  change pred ν.val y S σ * W S σ - pred ν.val y A σ * W S σ ≤ _
  rw [← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _)

end UniqueCFT.Report.Collar
end
