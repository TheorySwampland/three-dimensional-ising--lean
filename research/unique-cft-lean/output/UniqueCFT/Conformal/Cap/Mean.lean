module

public import UniqueCFT.Conformal.Cap.WedgeTurn
import Mathlib.Tactic.Ring

/-! A common nonnegative directional charge gives the same correction
to both endpoint averages. Reversing the angular parametrization
preserves the integrals of the two periodic readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open Geometry.Cone MeasureTheory
open scoped Real

variable {p t : ℝ} {W C q : ℝ → ℝ}

theorem integrable_gap (hw : Integrable W turn) (hc : Integrable C turn)
    (h : ∀ θ, t * (W θ - C θ) = q θ) : Integrable q turn := by
  rw [← funext h]
  exact (hw.sub hc).const_mul _

theorem mean_of_gap (ht : 0 < t) (hw : Integrable W turn) (he : mean W = p * (t-0))
    (hc : Integrable C turn) (h : ∀ θ, t * (W θ - C θ) = q θ) :
    mean C = p*t - mean q/t := by
  have hv : mean q = t * (mean W - mean C) := by
    unfold mean
    rw [← funext h,integral_const_mul,integral_sub hw hc]
    ring
  rw [hv,mul_div_cancel_left₀ _ ht.ne',he,sub_zero,sub_sub_cancel]

theorem mean_of_gap_neg (ht : 0 < t) (hw : Integrable W turn) (he : mean W = p * (t-0))
    (hc : Integrable C turn) (h : ∀ θ, t * (W (-θ) - C (-θ)) = q θ)
    (hW : Function.Periodic W (2*π)) (hC : Function.Periodic C (2*π)) :
    mean C = p*t - mean q/t := by
  obtain ⟨hw',he'⟩ := turn_mean_neg hW hw
  obtain ⟨hc',hf⟩ := turn_mean_neg hC hc
  exact hf.symm.trans (mean_of_gap ht hw' (he'.trans he) hc' h)

end UniqueCFT.Cap
end
