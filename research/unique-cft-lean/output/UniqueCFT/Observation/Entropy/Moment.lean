module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Real moments under a common reference measure. Taking a negative
exponent gives the inverse moment used for local likelihood ratios. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A raw moment bound, including finiteness of the integral. -/
structure RpowBound (Γ : Measure Ω) (u : Ω → ℝ) (p K : ℝ) : Prop where
  integrable : Integrable (fun x => u x ^ p) Γ
  integral_le : (∫ x, u x ^ p ∂Γ) ≤ K

variable {Γ : Measure Ω} {u : Ω → ℝ} {p K L : ℝ}

theorem RpowBound.mono (h : RpowBound Γ u p K) (hle : K ≤ L) :
    RpowBound Γ u p L :=
  ⟨h.integrable, h.integral_le.trans hle⟩

theorem RpowBound.nonneg (h : RpowBound Γ u p K) (hu : ∀ᵐ x ∂Γ, 0 ≤ u x) : 0 ≤ K := by
  refine le_trans (integral_nonneg_of_ae ?_) h.integral_le
  filter_upwards [hu] with x hx using Real.rpow_nonneg hx _

end UniqueCFT.Observation
end
