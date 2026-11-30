module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Horizontal contour shifts for complex integrals on closed strips. -/

@[expose] public section

noncomputable section

namespace NonzeroQFT

open Complex Filter MeasureTheory Set
open scoped Topology

/-- The integral on a horizontal line agrees with its translate across a strip when
an integrable majorant vanishes at both ends. -/
theorem integral_horizontal_shift (f : ℂ → ℂ) (s : ℝ)
    (hd : DifferentiableOn ℂ f {z | z.im ∈ uIcc 0 s})
    (M : ℝ → ℝ) (hM : Integrable M)
    (hdecay₁ : Tendsto M atTop (𝓝 0)) (hdecay₂ : Tendsto M atBot (𝓝 0))
    (hbound : ∀ x y : ℝ, y ∈ uIcc 0 s → ‖f (x + y * I)‖ ≤ M x) :
    (∫ x : ℝ, f (x + s * I)) = ∫ x : ℝ, f (x : ℂ) := by
  have hint (y : ℝ) (hy : y ∈ uIcc 0 s) :
      Integrable (fun x : ℝ ↦ f (x + y * I)) := by
    have hmap : MapsTo (fun x : ℝ ↦ (x : ℂ) + y * I) univ
        {z | z.im ∈ uIcc 0 s} := by
      intro x _
      simpa [Complex.add_im, Complex.mul_im] using hy
    have hc : Continuous (fun x : ℝ ↦ (x : ℂ) + y * I) := by fun_prop
    have hslice := continuousOn_univ.mp (hd.continuousOn.comp hc.continuousOn hmap)
    exact hM.mono' hslice.aestronglyMeasurable (Eventually.of_forall fun x ↦ hbound x y hy)
  have hbottom : Integrable (fun x : ℝ ↦ f (x : ℂ)) := by
    simpa using hint 0 left_mem_uIcc
  let V (x : ℝ) : ℂ := ∫ y : ℝ in 0..s, f (x + y * I)
  have hV (x : ℝ) : ‖V x‖ ≤ M x * |s| := by
    simpa [V] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := s) (f := fun y : ℝ ↦ f (x + y * I))
      (fun y hy ↦ hbound x y (uIoc_subset_uIcc hy))
  have hV₁ : Tendsto V atTop (𝓝 0) :=
    squeeze_zero_norm hV (by simpa using hdecay₁.mul_const |s|)
  have hV₂ : Tendsto V atBot (𝓝 0) :=
    squeeze_zero_norm hV (by simpa using hdecay₂.mul_const |s|)
  have hneg : Tendsto (fun R : ℝ ↦ -R) atTop atBot := tendsto_neg_atTop_atBot
  have hrect (R : ℝ) :
      (∫ x : ℝ in -R..R, f (x : ℂ)) - (∫ x : ℝ in -R..R, f (x + s * I)) +
        I • V R - I • V (-R) = 0 := by
    let z : ℂ := ((-R : ℝ) : ℂ)
    let w : ℂ := (R : ℂ) + s * I
    have hwre : w.re = R := by simp [w, Complex.mul_re]
    have hwim : w.im = s := by simp [w, Complex.mul_im]
    simpa [V, z, hwre, hwim] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w
        (hd.mono fun _ hz ↦ by simpa [z, hwim] using hz.2)
  have hlim :=
    (((intervalIntegral_tendsto_integral hbottom hneg tendsto_id).sub
      (intervalIntegral_tendsto_integral (hint s right_mem_uIcc) hneg tendsto_id)).add
        (hV₁.const_smul I)).sub ((hV₂.comp hneg).const_smul I)
  have heq := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr (fun R : ℝ ↦ (hrect R).symm))
  exact (sub_eq_zero.mp (by simpa using heq)).symm

end NonzeroQFT
