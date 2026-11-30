module

public import NonzeroQFT.AngularHeightWindow
public import NonzeroQFT.AngularMiddleLimit

/-! A signed, recentered rectangle from the actual real limit of a dyadic cutoff
sequence. No independently constructed scalar ordered-tube profile is needed. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open NonzeroQFT Complex Filter Set Metric
open scoped Topology

/-- Local uniform convergence produces the holomorphic window with the physical
orientation of the real trace. A norm estimate at imaginary height b then controls
the appropriate upper or lower point of the physical strip. -/
theorem angularHeightWindow_of_signed_cutoffs
    {s a b sign D H : ℝ} (ha : 0 < a) (hb : 0 < b) (hsign : |sign| = 1) (hD : 0 ≤ D)
    (S : ℝ → ℂ) (F : ℕ → ℂ → ℂ)
    (hF : ∀ j, DifferentiableOn ℂ (F j) (twoPointAngularRectangle 0 a (b+1)))
    (hbox : ∀ j z, z ∈ twoPointAngularRectangle 0 a (b+1) → ‖F (j+1) z - F j z‖ ≤ D*4^j)
    (hsmall : ∀ j (x : ℝ), |x| < a →
      ‖F (j+1) x - F j x‖ ≤ D*4^j*Real.exp (-Real.exp (4^j)))
    (hreal : ∀ x : ℝ, |x| < a → Tendsto (fun j => F j x) atTop (𝓝 (S (s+sign*x))))
    (hheight : ∀ L : ℂ, Tendsto (fun j => F j (b*I)) atTop (𝓝 L) → ‖L‖ ≤ H) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (twoPointAngularRectangle s a (b+1)) ∧
      (∀ x : ℝ, |x-s| < a → G x = S x) ∧ ‖G ((s : ℂ) + ((sign*b : ℝ) : ℂ)*I)‖ ≤ H := by
  let U := twoPointAngularRectangle 0 a (b+1)
  have hball : ball (0:ℂ) (min a (b+1)) ⊆ U := by
    intro z hz
    have hnorm := lt_min_iff.mp (mem_ball_zero_iff.mp hz)
    exact ⟨by simpa using (Complex.abs_re_le_norm z).trans_lt hnorm.1,
      (Complex.abs_im_le_norm z).trans_lt hnorm.2⟩
  have hconv : Convex ℝ U := by
    have he : U = reCLM ⁻¹' ball 0 a ∩ imCLM ⁻¹' ball 0 (b+1) := by
      ext z
      simp [U, twoPointAngularRectangle]
    rw [he]
    exact ((convex_ball (0:ℝ) a).linear_preimage reCLM.toLinearMap).inter
      ((convex_ball (0:ℝ) (b+1)).linear_preimage imCLM.toLinearMap)
  obtain ⟨P,hP,hlim⟩ := exists_angular_cutoff_limit_of_real (isOpen_twoPointAngularRectangle 0 a (b+1))
    hconv (lt_min ha (by linarith)) hball hF hD (by norm_num : (0:ℝ) ≤ 4) (a := 1) (b := 1)
    zero_lt_one zero_lt_one (Eventually.of_forall hbox) (Eventually.of_forall fun j x hx => by
      simpa using hsmall j x (lt_min_iff.mp hx).1)
  let g (w : ℂ) := (sign : ℂ)*(w-s)
  have hd : Differentiable ℂ g := by unfold g; fun_prop
  have hr (w : ℂ) : (g w).re = sign*(w.re-s) := by simp [g, Complex.mul_re]
  have hi (w : ℂ) : (g w).im = sign*w.im := by simp [g, Complex.mul_im]
  have hm : MapsTo g (twoPointAngularRectangle s a (b+1)) U := by
    intro z hz
    change |(g z).re-0| < a ∧ |(g z).im| < b+1
    rwa [sub_zero, hr, hi, abs_mul, abs_mul, hsign, one_mul, one_mul]
  have hss : sign*sign = 1 := by
    rw [← sq, ← sq_abs, hsign, one_pow]
  refine ⟨P ∘ g, hP.comp hd.differentiableOn hm, fun x hx => ?_, ?_⟩
  · have hx' : |sign*(x-s)| < a := by simpa [abs_mul, hsign] using hx
    have hxU : (((sign*(x-s) : ℝ) : ℂ)) ∈ U :=
      ⟨by simpa using hx', by simp; linarith⟩
    have hval := tendsto_nhds_unique (hlim.tendsto_at hxU) (hreal _ hx')
    have hsx : s + sign*(sign*(x-s)) = x := by rw [← mul_assoc, hss]; ring
    simpa [Function.comp_def, g, Complex.ofReal_sub, Complex.ofReal_mul, hsx] using hval
  · have hpt : (b : ℂ)*I ∈ U := by
      change |((b:ℂ)*I).re-0| < a ∧ |((b:ℂ)*I).im| < b+1
      simp [Complex.mul_re, Complex.mul_im, abs_of_pos hb, ha]
    have hcomplex : (sign : ℂ)*(sign : ℂ) = 1 := by exact_mod_cast hss
    have harg : g ((s : ℂ) + ((sign*b : ℝ) : ℂ)*I) = b*I := by
      simp only [g, add_sub_cancel_left, Complex.ofReal_mul]
      linear_combination (b:ℂ)*I*hcomplex
    simpa only [Function.comp_apply, harg] using hheight _ (hlim.tendsto_at hpt)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
