module

public import StressTensor.Local.Remote.Split

/-! A masked inner score paired with an exterior test is exactly one
weighted Gaussian integral on the larger detector. Only the spin signal
inside the unobserved part of the inner box is set equal to zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation
open StressTensor.Affine (Space rawSignal)
open scoped RealInnerProductSpace

variable (ν : CriticalState) (b : Site → ℝ) (u : Site → Point 2) (γ : Site → ℝ)
    (I : Finset Site) {D T : Finset Site} (hDT : D ⊆ T)

theorem report {F : Space T → ℝ} (hf : Measurable F) (he : Exterior D F)
    (hi : ∀ s, MemLp (fun y => F (y+s)) 2 (stdGaussian (Space T))) :
    (∫ σ, Affine.meanScore ν D b u γ (Ward.mask D I) σ *
      (∫ y, F (y + rawSignal T b σ) ∂stdGaussian (Space T)) ∂ν.val.toMeasure) =
      ∫ y, Affine.score ν D b u γ (readProjection (embed hDT) y) *
        (Mixture.density (Affine.prior ν T) (Affine.signal T (visible D I b)) y * F y)
        ∂stdGaussian (Space T) := by
  let S := Affine.signal T (visible D I b)
  let p := Affine.prior ν T
  let U := Affine.score ν D b u γ
  let r := readProjection (embed hDT)
  let G := fun y => U (r y) * F y
  have hu : Measurable U := (Affine.score_continuous ν D b u γ).measurable
  have hr := measurePreserving_readProjection (embed hDT)
  have hm : Measurable G := (hu.comp hr.measurable).mul hf
  have h₁ (i : Affine.State T) : Integrable (fun y => G (y + S i)) (stdGaussian (Space T)) := by
    have hw := (Affine.score_shift ν D b u γ (r (S i))).comp_measurePreserving hr
    simp only [G, map_add]
    exact hw.integrable_mul (hi (S i))
  have hp := Affine.prior_nonneg ν T
  have htot := Affine.prior_total ν T
  have hu' := integral_report p S hp htot G hm h₁
  rw [reportLaw, (Mixture.isDensity p S hp htot).integral_densityMeasure] at hu'
  have hm' := Affine.integral_state ν T (fun i => ∫ y, G (y + S i) ∂stdGaussian (Space T))
  refine Eq.trans ?_ ((hm'.trans hu'.symm).trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun σ => ?_
    simp only [G, r, S, Affine.signal_read]
    rw [split_shift hDT hu hf he, read_visible]
    simp only [he.visible_eq]
    rfl
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => mul_left_comm _ _ _

variable {v w : Space T}

theorem wick_report (hv : ∀ i : ↥T, i.val ∈ D → v i = 0)
    (hw : ∀ i : ↥T, i.val ∈ D → w i = 0) :
    (∫ σ, Affine.meanScore ν D b u γ (Ward.mask D I) σ *
      (⟪v,rawSignal T b σ⟫ * ⟪w,rawSignal T b σ⟫) ∂ν.val.toMeasure) =
      ∫ y, Affine.score ν D b u γ (readProjection (embed hDT) y) *
        (Mixture.density (Affine.prior ν T) (Affine.signal T (visible D I b)) y * wick v w y)
        ∂stdGaussian (Space T) := by
  simpa only [wick_recover] using report ν b u γ I hDT (wick_continuous v w).measurable
    (wick_exterior hv hw) (fun s => wick_moments v w s 2 (by simp))

theorem cosine_report (hv : ∀ i : ↥T, i.val ∈ D → v i = 0) :
    (∫ σ, Affine.meanScore ν D b u γ (Ward.mask D I) σ *
      Real.cos ⟪v,rawSignal T b σ⟫ ∂ν.val.toMeasure) =
      ∫ y, Affine.score ν D b u γ (readProjection (embed hDT) y) *
        (Mixture.density (Affine.prior ν T) (Affine.signal T (visible D I b)) y * cosine v y)
        ∂stdGaussian (Space T) := by
  simpa only [cosine_recover] using report ν b u γ I hDT (cosine_continuous v).measurable
    (cosine_exterior hv) (fun s => cosine_moments v s 2 (by simp))

end StressTensor.Local.Remote
end
