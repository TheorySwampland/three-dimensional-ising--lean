module

public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Periodic real parameters for a chart with bounded complex coordinate sections. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Set Metric

/-- Sine on the torus of period one, with the standard real normalization. -/
def periodOneSine (x : UnitAddCircle) : ℝ := (AddCircle.toCircle x : ℂ).im

@[simp] theorem periodOneSine_coe (t : ℝ) :
    periodOneSine (t : UnitAddCircle) = Real.sin (2 * Real.pi * t) := by
  simp only [periodOneSine, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]

private theorem abs_periodOneSine_le_one (x : UnitAddCircle) : |periodOneSine x| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _)

private theorem norm_sin_le_exp_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (norm_sub_le _ _).trans
  simp only [Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, neg_neg]
  linarith [Real.exp_le_exp.mpr (le_abs_self z.im), Real.exp_le_exp.mpr (neg_le_abs z.im)]

/-- A real cube with single-variable extensions to a common disk gives a periodic function
on a real torus. Every lifted coordinate slice extends to the same complex strip with the
original bound. Its real trace is explicitly parametrized by scaled sines. -/
theorem exists_periodic_sine_sections_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {r B : ℝ} (hr : 0 < r) (hf : ContinuousOn f (closedBall 0 r))
    (hsec : ∀ i (u : ι → ℝ), ‖u‖ ≤ r → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 (2*r)) ∧ (∀ z ∈ ball 0 (2*r), ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, |t| ≤ r → G t = (f (Function.update u i t) : ℂ)) :
    ∃ q : C(UnitAddTorus ι, ℂ),
      (∀ u : ι → ℝ, q (fun i => (u i : UnitAddCircle)) =
        (f (fun i => (r / Real.exp 1) * Real.sin (2 * Real.pi * u i)) : ℂ)) ∧
      ∀ (i : ι) x, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | |z.im| < 1 / (2 * Real.pi)} ∧
        (∀ z : ℂ, |z.im| < 1 / (2 * Real.pi) → ‖G z‖ ≤ B) ∧
        ∀ t : ℝ, G t = q (Function.update x i (t : UnitAddCircle)) := by
  let c := r / Real.exp 1
  let γ := 1 / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c ≤ r := (div_le_self hr.le (Real.one_le_exp (by norm_num)))
  let P (x : UnitAddTorus ι) (i : ι) := c * periodOneSine (x i)
  have hp : Continuous P := by
    apply continuous_pi
    intro i
    unfold P periodOneSine
    fun_prop
  have hpbound (x : UnitAddTorus ι) : ‖P x‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro i
    simp only [P, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    exact (mul_le_of_le_one_right hc.le (abs_periodOneSine_le_one _)).trans hc'
  let q : C(UnitAddTorus ι, ℂ) := ⟨fun x => (f (P x) : ℂ), Complex.continuous_ofReal.comp
    (hf.comp_continuous hp fun x => by simpa using hpbound x)⟩
  refine ⟨q,fun u => ?_, fun i x => ?_⟩
  · simp [q, P, c]
  obtain ⟨G,hG,hB,hreal⟩ := hsec i (P x) (hpbound x)
  let s (z : ℂ) := (c : ℂ) * Complex.sin ((2 * Real.pi : ℝ) * z)
  have hmaps : MapsTo s {z : ℂ | |z.im| < γ} (ball 0 (2 * r)) := by
    intro z hz
    have hz' : (2 * Real.pi) * |z.im| < 1 := by
      simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hz
    have hmul : |(((2 * Real.pi : ℝ) : ℂ) * z).im| ≤ 1 := by
      simpa only [Complex.im_ofReal_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] using hz'.le
    apply mem_ball_zero_iff.mpr
    calc
      ‖s z‖ = c * ‖Complex.sin ((2 * Real.pi : ℝ) * z)‖ := by simp [s, abs_of_pos hc]
      _ ≤ c * Real.exp 1 := mul_le_mul_of_nonneg_left
        ((norm_sin_le_exp_im _).trans (Real.exp_le_exp.mpr hmul)) hc.le
      _ = r := div_mul_cancel₀ _ (Real.exp_pos _).ne'
      _ < 2 * r := by linarith
  have hs : Differentiable ℂ s := by unfold s; fun_prop
  refine ⟨G ∘ s,hG.comp hs.differentiableOn hmaps, fun z hz => hB _ (hmaps hz), fun t => ?_⟩
  have ht : |c * Real.sin (2 * Real.pi * t)| ≤ r := by
    rw [abs_mul, abs_of_pos hc]
    exact (mul_le_of_le_one_right hc.le (Real.abs_sin_le_one _)).trans hc'
  have hsreal : s (t : ℂ) = (c * Real.sin (2 * Real.pi * t) : ℝ) := by
    simp only [s, Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_ofNat]
  rw [Function.comp_apply, hsreal, hreal _ ht]
  change (f _ : ℂ) = f (P _)
  congr 2
  funext j
  by_cases hj : j = i <;> simp [P, hj]

/-- The sine parametrization and its bounded coordinate strips have positive scale and width. -/
theorem exists_periodic_sine_sections {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {r B : ℝ} (hr : 0 < r) (hf : ContinuousOn f (closedBall 0 r))
    (hsec : ∀ i (u : ι → ℝ), ‖u‖ ≤ r → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 (2*r)) ∧ (∀ z ∈ ball 0 (2*r), ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, |t| ≤ r → G t = (f (Function.update u i t) : ℂ)) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ q : C(UnitAddTorus ι, ℂ),
      (∀ u : ι → ℝ, q (fun i => (u i : UnitAddCircle)) =
        (f (fun i => c * Real.sin (2 * Real.pi * u i)) : ℂ)) ∧
      ∀ (i : ι) x, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | |z.im| < γ} ∧
        (∀ z : ℂ, |z.im| < γ → ‖G z‖ ≤ B) ∧
        ∀ t : ℝ, G t = q (Function.update x i (t : UnitAddCircle)) :=
  ⟨r / Real.exp 1, by positivity, 1 / (2 * Real.pi), by positivity,
    exists_periodic_sine_sections_fixed hr hf hsec⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
