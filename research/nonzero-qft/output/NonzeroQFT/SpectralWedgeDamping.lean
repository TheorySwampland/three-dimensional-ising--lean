module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.L2Space

/-!
Gaussian domination for the individually shifted logarithmic Fourier branches, equations
(A9)–(A10) of the [rotation audit](https://github.com/TheorySwampland/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit-gpt-6-astra-pro-3.3.4/work/rotation-audit.md).
-/

@[expose] public section
noncomputable section
namespace NonzeroQFT.SpectralWedge

open Complex Filter MeasureTheory
open scoped Topology

/-- The nonvanishing damping factor (A10) in logarithmic momentum coordinates. -/
def spectralWedgeDamping (L : ℝ) (a b : ℂ) : ℂ :=
  Complex.exp (-(L : ℂ) * (Complex.exp a + Complex.exp b) - (a ^ 2 + b ^ 2))

theorem spectralWedgeDamping_ne_zero (L : ℝ) (a b : ℂ) :
    spectralWedgeDamping L a b ≠ 0 :=
  Complex.exp_ne_zero _

theorem spectralWedgeDamping_swap (L : ℝ) (a b : ℂ) :
    spectralWedgeDamping L b a = spectralWedgeDamping L a b := by
  simp [spectralWedgeDamping, add_comm]

theorem differentiable_spectralWedgeDamping (L : ℝ) :
    Differentiable ℂ (fun ab : ℂ × ℂ => spectralWedgeDamping L ab.1 ab.2) := by
  unfold spectralWedgeDamping
  fun_prop

/-- Exponentiating the log strip lands in the right momentum half-plane. -/
theorem re_exp_pos_of_abs_im_lt {z : ℂ} (hz : |z.im| < Real.pi / 2) :
    0 < (Complex.exp z).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hz))

/-- Damping preserves the holomorphy of the logarithmic branch in the shifted coordinate. -/
theorem differentiableOn_spectralWedgeDamping_mul {F : ℂ → ℝ → ℂ}
    (hF : ∀ p, DifferentiableOn ℂ (fun q => F q p) {q : ℂ | 0 < q.re}) (L y : ℝ) :
    DifferentiableOn ℂ (fun z => spectralWedgeDamping L z y * F (Complex.exp z) (Real.exp y))
      {z : ℂ | |z.im| < Real.pi / 2} := by
  have hd : Differentiable ℂ (fun z : ℂ => (z, (y : ℂ))) := by fun_prop
  exact ((differentiable_spectralWedgeDamping L).comp hd).differentiableOn.mul
    ((hF (Real.exp y)).comp Complex.differentiable_exp.differentiableOn
      fun _ hz => re_exp_pos_of_abs_im_lt hz)

/-- A common Gaussian majorant for the horizontal lines in either logarithmic momentum. -/
def spectralWedgeGaussian (x : ℝ × ℝ) : ℝ :=
  Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2)

lemma spectralWedgeGaussian_mul (x y : ℝ) :
    spectralWedgeGaussian (x, y) =
      Real.exp (-(x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2) := by
  rw [← Real.exp_add]
  unfold spectralWedgeGaussian
  congr 1
  ring

lemma spectralWedgeGaussian_swap (x y : ℝ) :
    spectralWedgeGaussian (y, x) = spectralWedgeGaussian (x, y) := by
  simp [spectralWedgeGaussian, add_comm]

private lemma integrable_exp_neg_mul_sum_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ × ℝ => Real.exp (-b * (x.1 ^ 2 + x.2 ^ 2))) volume := by
  change Integrable _ ((volume : Measure ℝ).prod (volume : Measure ℝ))
  simpa only [mul_add, Real.exp_add] using
    (integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)

lemma integrable_spectralWedgeGaussian :
    Integrable spectralWedgeGaussian volume := by
  convert integrable_exp_neg_mul_sum_sq (b := 1 / 2) (by norm_num) using 2 with x
  unfold spectralWedgeGaussian
  congr 1
  ring

lemma memLp_spectralWedgeGaussian :
    MemLp spectralWedgeGaussian 2 volume := by
  refine (memLp_two_iff_integrable_sq (by unfold spectralWedgeGaussian; fun_prop)).2 ?_
  convert integrable_exp_neg_mul_sum_sq (b := 1) (by norm_num) using 2 with x
  unfold spectralWedgeGaussian
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private lemma integrable_exp_neg_sq_div_two :
    Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) volume := by
  convert integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num) using 2 with x
  congr 1
  ring

lemma integrable_spectralWedgeGaussian_slice (y : ℝ) :
    Integrable (fun x : ℝ => spectralWedgeGaussian (x, y)) volume := by
  simpa only [spectralWedgeGaussian_mul] using
    integrable_exp_neg_sq_div_two.mul_const (Real.exp (-(y ^ 2) / 2))

private lemma tendsto_exp_neg_sq_div_two_atTop :
    Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
  convert Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (r := -(1 / 2 : ℝ))
      (by norm_num)) using 1
  funext x
  simp only [Function.comp_apply]
  congr 1
  ring

private lemma tendsto_exp_neg_sq_div_two_atBot :
    Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) atBot (𝓝 0) := by
  simpa only [Function.comp_def, neg_sq] using
    tendsto_exp_neg_sq_div_two_atTop.comp (tendsto_neg_atBot_atTop (G := ℝ))

lemma tendsto_spectralWedgeGaussian_slice_atTop (y : ℝ) :
    Tendsto (fun x : ℝ => spectralWedgeGaussian (x, y)) atTop (𝓝 0) := by
  simpa only [spectralWedgeGaussian_mul, zero_mul] using
    tendsto_exp_neg_sq_div_two_atTop.mul_const (Real.exp (-(y ^ 2) / 2))

lemma tendsto_spectralWedgeGaussian_slice_atBot (y : ℝ) :
    Tendsto (fun x : ℝ => spectralWedgeGaussian (x, y)) atBot (𝓝 0) := by
  simpa only [spectralWedgeGaussian_mul, zero_mul] using
    tendsto_exp_neg_sq_div_two_atBot.mul_const (Real.exp (-(y ^ 2) / 2))

/-- The coefficient in the common Gaussian majorant. -/
def spectralWedgeGaussianConstant (C α : ℝ) : ℝ :=
  C * Real.exp (α ^ 2) * (1 + Real.exp (1 / 2) / Real.cos α)

theorem spectralWedgeGaussianConstant_nonneg {C α : ℝ}
    (hC : 0 ≤ C) (hα : |α| < Real.pi / 2) :
    0 ≤ spectralWedgeGaussianConstant C α := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo (abs_lt.mp hα)
  unfold spectralWedgeGaussianConstant
  positivity

private theorem spectralWedgeGaussian_absorb (x y c : ℝ) (hc : 0 < c) :
    Real.exp (-x ^ 2 - y ^ 2) * (1 + Real.exp (-x) / c) ≤
      (1 + Real.exp (1 / 2) / c) * spectralWedgeGaussian (x, y) := by
  have h₁ : Real.exp (-x ^ 2 - y ^ 2) ≤ spectralWedgeGaussian (x, y) := by
    apply Real.exp_le_exp.mpr
    dsimp [spectralWedgeGaussian]
    nlinarith [sq_nonneg x, sq_nonneg y]
  have h₂ : Real.exp (-x ^ 2 - y ^ 2) * Real.exp (-x) ≤
      Real.exp (1 / 2) * spectralWedgeGaussian (x, y) := by
    unfold spectralWedgeGaussian
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp
    nlinarith [sq_nonneg (x + 1), sq_nonneg y]
  calc
    _ = Real.exp (-x ^ 2 - y ^ 2) + (Real.exp (-x ^ 2 - y ^ 2) * Real.exp (-x)) / c := by ring
    _ ≤ spectralWedgeGaussian (x, y) +
        (Real.exp (1 / 2) * spectralWedgeGaussian (x, y)) / c :=
      add_le_add h₁ (div_le_div_of_nonneg_right h₂ hc.le)
    _ = _ := by ring

/-- The right half-plane Fourier bound (A9), together with (A10), gives a common
pointwise Gaussian majorant for every horizontal shift of the first log coordinate. -/
theorem norm_spectralWedgeDamping_mul_le {F : ℂ → ℝ → ℂ} {A C L α : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    (hL : A * Real.tan α ≤ L)
    (hF : ∀ q p, 0 < q.re →
      ‖F q p‖ ≤ C * Real.exp (A * |q.im|) * (1 + |q.re|⁻¹))
    (x y : ℝ) {s : ℝ} (hs : |s| ≤ α) :
    ‖spectralWedgeDamping L ((x : ℂ) + s * Complex.I) y *
        F (Complex.exp ((x : ℂ) + s * Complex.I)) (Real.exp y)‖ ≤
      spectralWedgeGaussianConstant C α * spectralWedgeGaussian (x, y) := by
  let z : ℂ := (x : ℂ) + s * Complex.I
  have hzre : z.re = x := by simp [z]
  have hzim : z.im = s := by simp [z]
  have hqre : (Complex.exp z).re = Real.exp x * Real.cos s := by
    simp [Complex.exp_re, hzre, hzim]
  have hqim : |(Complex.exp z).im| = Real.exp x * |Real.sin s| := by
    simp [Complex.exp_im, hzre, hzim, abs_mul, abs_of_pos (Real.exp_pos x)]
  have hαabs : |α| < Real.pi / 2 := by simpa [abs_of_nonneg hα₀] using hα
  have hsabs : |s| < Real.pi / 2 := hs.trans_lt hα
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo (abs_lt.mp hαabs)
  have hcoss : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo (abs_lt.mp hsabs)
  have hcos : Real.cos α ≤ Real.cos s := by
    rw [← Real.cos_abs s]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg s, by linarith [Real.pi_pos]⟩ ⟨hα₀, by linarith [Real.pi_pos]⟩ hs
  have htan : Real.tan |s| ≤ Real.tan α := by
    apply Real.strictMonoOn_tan.monotoneOn
    · exact ⟨by linarith [abs_nonneg s, Real.pi_pos], hsabs⟩
    · exact ⟨by linarith [Real.pi_pos], hα⟩
    · exact hs
  have hL₀ : 0 ≤ L :=
    (mul_nonneg hA (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₀ hα.le)).trans hL
  have hcut : A * |Real.sin s| ≤ L * Real.cos s := by
    have h := (mul_le_mul_of_nonneg_left htan hA).trans hL
    rw [Real.tan_eq_sin_div_cos, Real.cos_abs, ← mul_div_assoc] at h
    have hsin := Real.abs_sin_eq_sin_abs_of_abs_le_pi (x := s) (by linarith [Real.pi_pos])
    rw [hsin]
    exact (div_le_iff₀ hcoss).mp h
  have hqpos : 0 < (Complex.exp z).re := by rw [hqre]; positivity
  have hinv : |(Complex.exp z).re|⁻¹ ≤ Real.exp (-x) / Real.cos α := by
    rw [abs_of_pos hqpos, hqre, mul_inv, Real.exp_neg, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hcosα hcos) (by positivity)
  have hnorm : ‖spectralWedgeDamping L z y‖ =
      Real.exp (-L * (Real.exp x * Real.cos s + Real.exp y) - (x ^ 2 - s ^ 2 + y ^ 2)) := by
    rw [spectralWedgeDamping, Complex.norm_exp, Complex.sub_re, neg_mul,
      Complex.neg_re, Complex.re_ofReal_mul, Complex.add_re, hqre, ← Complex.ofReal_exp,
      Complex.ofReal_re, Complex.add_re, pow_two z, Complex.mul_re, hzre, hzim,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    congr 1
    ring
  have hcoeff : (-(L * Real.cos s) + A * |Real.sin s|) * Real.exp x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg x)
  have htail : 0 ≤ L * Real.exp y := mul_nonneg hL₀ (Real.exp_nonneg y)
  have hs₂ : s ^ 2 ≤ α ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hα₀] using hs)
  have hexp :
      ‖spectralWedgeDamping L z y‖ * Real.exp (A * |(Complex.exp z).im|) ≤
        Real.exp (α ^ 2) * Real.exp (-x ^ 2 - y ^ 2) := by
    rw [hnorm, hqim, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  change ‖spectralWedgeDamping L z y * F (Complex.exp z) (Real.exp y)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖spectralWedgeDamping L z y‖ *
        (C * Real.exp (A * |(Complex.exp z).im|) * (1 + |(Complex.exp z).re|⁻¹)) :=
      mul_le_mul_of_nonneg_left (hF (Complex.exp z) (Real.exp y) hqpos) (norm_nonneg _)
    _ = (C * (‖spectralWedgeDamping L z y‖ * Real.exp (A * |(Complex.exp z).im|))) *
        (1 + |(Complex.exp z).re|⁻¹) := by ring
    _ ≤ (C * (Real.exp (α ^ 2) * Real.exp (-x ^ 2 - y ^ 2))) *
        (1 + Real.exp (-x) / Real.cos α) := by
      gcongr
    _ = (C * Real.exp (α ^ 2)) *
        (Real.exp (-x ^ 2 - y ^ 2) * (1 + Real.exp (-x) / Real.cos α)) := by ring
    _ ≤ (C * Real.exp (α ^ 2)) *
        ((1 + Real.exp (1 / 2) / Real.cos α) * spectralWedgeGaussian (x, y)) :=
      mul_le_mul_of_nonneg_left (spectralWedgeGaussian_absorb x y _ hcosα) (by positivity)
    _ = _ := by simp only [spectralWedgeGaussianConstant, mul_assoc]

/-- The same majorant controls a shift of the second log coordinate. -/
theorem norm_spectralWedgeDamping_mul_swap_le {F : ℂ → ℝ → ℂ} {A C L α : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    (hL : A * Real.tan α ≤ L)
    (hF : ∀ q p, 0 < q.re →
      ‖F q p‖ ≤ C * Real.exp (A * |q.im|) * (1 + |q.re|⁻¹))
    (x y : ℝ) {s : ℝ} (hs : |s| ≤ α) :
    ‖spectralWedgeDamping L x ((y : ℂ) + s * Complex.I) *
        F (Complex.exp ((y : ℂ) + s * Complex.I)) (Real.exp x)‖ ≤
      spectralWedgeGaussianConstant C α * spectralWedgeGaussian (x, y) := by
  simpa only [spectralWedgeDamping_swap L x _, spectralWedgeGaussian_swap x y] using
    norm_spectralWedgeDamping_mul_le hA hC hα₀ hα hL hF y x hs

/-- A measurable shifted branch with the pointwise Gaussian bound belongs to both
spaces used by the contour shift and Plancherel. -/
theorem integrable_memLp_of_spectralWedgeGaussian_bound {f : ℝ × ℝ → ℂ} {K : ℝ}
    (hf : AEStronglyMeasurable f volume) (h : ∀ x, ‖f x‖ ≤ K * spectralWedgeGaussian x) :
    Integrable f volume ∧ MemLp f 2 volume :=
  ⟨(integrable_spectralWedgeGaussian.const_mul K).mono' hf (Eventually.of_forall h),
    (memLp_spectralWedgeGaussian.const_mul K).mono' hf (Eventually.of_forall h)⟩

/-- Each damped horizontal line vanishes at both ends. -/
theorem tendsto_zero_of_spectralWedgeGaussian_slice_bound {f : ℝ → ℂ} {K y : ℝ}
    (h : ∀ x, ‖f x‖ ≤ K * spectralWedgeGaussian (x, y)) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) := by
  constructor
  · exact squeeze_zero_norm h (by
      simpa only [mul_zero] using (tendsto_spectralWedgeGaussian_slice_atTop y).const_mul K)
  · exact squeeze_zero_norm h (by
      simpa only [mul_zero] using (tendsto_spectralWedgeGaussian_slice_atBot y).const_mul K)

end NonzeroQFT.SpectralWedge
end
