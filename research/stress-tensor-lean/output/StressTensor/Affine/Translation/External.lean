module

public import StressTensor.Affine.Translation.Estimate

/-! An independent external noise space may enter the signed test
together with all spins. Its integration is included inside the
conditional absolute moment. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

variable {D : Finset Site} {ι : Type} [DecidableEq ι] {π : ↥D → ι}
    {ν : CriticalState} {b : Site → ℝ} {S : Finset ↥D} {V : Site → Point 2} {C : ℝ}
    {f : Space D → ℝ} {Ω : Type*} [MeasurableSpace Ω] {χ : Measure Ω} [IsProbabilityMeasure χ]

theorem conditional_mono {F G : SpinConfiguration → ℝ}
    (hf : Integrable F ν.val.toMeasure) (hg : Integrable G ν.val.toMeasure)
    (h : ∀ σ, |F σ| ≤ G σ) (D : Finset Site) :
    lpNorm (conditional ν D (fun σ => |F σ|)) 8 ν.val.toMeasure ≤
      lpNorm (conditional ν D G) 8 ν.val.toMeasure := by
  rw [← spinWeight_norm ν (conditional_local ν D (fun σ => |F σ|)),
    ← spinWeight_norm ν (conditional_local ν D G)]
  apply lpNorm_mono_real (spinWeight_lp _ _ _)
  have he (σ : SpinConfiguration) : |conditional ν D (fun τ => |F τ|) σ| ≤
      conditional ν D G σ := by
    refine (conditional_abs ν D (fun τ => |F τ|) σ).trans ?_
    simp only [abs_abs, conditional, recordValue]
    exact div_le_div_of_nonneg_right (integral_mono hf.abs.restrict hg.restrict h)
      measureReal_nonneg
  intro x
  rw [Real.norm_eq_abs]
  exact he _

theorem Fourth.external (h : Fourth ν b S V π C) (hc : 0 ≤ C)
    (hm : Measurable f) (hf : MemLp (lowReading π b S f) 8 (law ν D))
    {G : SpinConfiguration → Ω → ℝ} (hg : Integrable (Function.uncurry G) (ν.val.toMeasure.prod χ)) :
    |∫ σ, ∫ ξ, G σ ξ * spinPair ν b S V π f σ ∂χ ∂ν.val.toMeasure| ≤
      C * lpNorm (lowReading π b S f) 8 (law ν D) *
        lpNorm (conditional ν D (fun σ => ∫ ξ, |G σ ξ| ∂χ)) 8 ν.val.toMeasure := by
  let F := fun σ => ∫ ξ, G σ ξ ∂χ
  let H := fun σ => ∫ ξ, |G σ ξ| ∂χ
  have hi : Integrable F ν.val.toMeasure := hg.integral_prod_left
  have hj : Integrable H ν.val.toMeasure := hg.abs.integral_prod_left
  simp_rw [integral_mul_const]
  exact (h.weight hc hm hf hi).trans (mul_le_mul_of_nonneg_left
    (conditional_mono hi hj (fun _ => abs_integral_le_integral_abs) D)
    (mul_nonneg hc lpNorm_nonneg))

end StressTensor.Affine.Translation
end
