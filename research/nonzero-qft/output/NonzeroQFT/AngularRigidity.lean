module

public import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.Liouville

/-! Entire periodic functions with growth below the first nonzero angular frequency. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Asymptotics Complex Filter Function
open scoped Topology

private theorem bounded_above_im_of_exponential_bound {F : ℂ → ℂ} {T b C : ℝ}
    (hT : 0 < T) (hb : b < 2 * Real.pi / T) (hF : Differentiable ℂ F)
    (hp : Periodic F (T : ℂ)) (hbound : ∀ z, ‖F z‖ ≤ C * Real.exp (b * |z.im|)) :
    ∃ A K : ℝ, ∀ z : ℂ, A ≤ z.im → ‖F z‖ ≤ K := by
  let G : ℂ → ℂ := fun z => Periodic.qParam T z * F z
  have hq : Periodic (Periodic.qParam T) (T : ℂ) := by
    intro z
    have hTc : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
    unfold Periodic.qParam
    rw [mul_add, add_div, mul_div_cancel_right₀ _ hTc, exp_add, exp_two_pi_mul_I, mul_one]
  have hGp : Periodic G (T : ℂ) := hq.mul hp
  have hGa : Differentiable ℂ G :=
    (Periodic.differentiable_qParam (h := T)).mul hF
  have him : Tendsto im (comap im atTop) atTop := tendsto_comap
  have hlim : Tendsto (fun z : ℂ => C * Real.exp ((b - 2 * Real.pi / T) * z.im))
      (comap im atTop) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg (sub_neg.mpr hb))).const_mul C
  have hGzero : Tendsto G (comap im atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [him.eventually (eventually_ge_atTop (0 : ℝ))] with z hz
    dsimp [G]
    rw [norm_mul, Periodic.norm_qParam]
    calc
      Real.exp (-2 * Real.pi * z.im / T) * ‖F z‖
        ≤ Real.exp (-2 * Real.pi * z.im / T) * (C * Real.exp (b * z.im)) :=
          mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg hz] using hbound z)
            (Real.exp_nonneg _)
      _ = C * Real.exp ((b - 2 * Real.pi / T) * z.im) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  obtain ⟨K, hK⟩ := (Periodic.exp_decay_of_zero_at_inf hT hGp
    (Eventually.of_forall hGa) hGzero).bound
  have hbnd : ∀ᶠ z : ℂ in comap im atTop, ‖F z‖ ≤ K := by
    filter_upwards [hK] with z hz
    simp only [G, norm_mul, Periodic.norm_qParam, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hz
    exact le_of_mul_le_mul_right (by simpa only [mul_comm] using hz)
      (Real.exp_pos (-2 * Real.pi * z.im / T))
  obtain ⟨A, hA⟩ := eventually_atTop.1 (eventually_comap.1 hbnd)
  exact ⟨A, K, fun z hz => hA z.im hz z rfl⟩

/-- An entire function of positive real period `T` and exponential type strictly below
`2π/T` in the imaginary direction is constant. Multiplication by the cusp parameter
gives a function vanishing at the upper cusp. Its first-order zero there bounds the
original function, and the same argument at the lower cusp gives Liouville's theorem. -/
theorem entire_eq_of_periodic_of_exponential_bound {F : ℂ → ℂ} {T b C : ℝ}
    (hT : 0 < T) (hb : b < 2 * Real.pi / T) (hF : Differentiable ℂ F)
    (hp : Periodic F (T : ℂ)) (hbound : ∀ z, ‖F z‖ ≤ C * Real.exp (b * |z.im|))
    (z : ℂ) : F z = F 0 := by
  obtain ⟨A, K, hA⟩ := bounded_above_im_of_exponential_bound hT hb hF hp hbound
  have hpneg : Periodic (fun w => F (-w)) (T : ℂ) := by
    intro w
    simpa only [neg_add, sub_eq_add_neg] using hp.sub_eq (-w)
  obtain ⟨B, L, hB⟩ := bounded_above_im_of_exponential_bound hT hb
    (hF.comp differentiable_id.neg) hpneg (fun w => by simpa using hbound (-w))
  let R := max |A| |B|
  have hAR : A ≤ R := (le_abs_self _).trans (le_max_left _ _)
  have hBR : B ≤ R := (le_abs_self _).trans (le_max_right _ _)
  have hC : 0 ≤ C := (norm_nonneg (F 0)).trans (by simpa using hbound 0)
  apply hF.apply_eq_apply_of_bounded _ z 0
  refine isBounded_iff_forall_norm_le.2 ⟨max K (max L (C * Real.exp (|b| * R))), ?_⟩
  rintro _ ⟨w, rfl⟩
  by_cases hu : R ≤ w.im
  · exact (hA w (hAR.trans hu)).trans (le_max_left _ _)
  by_cases hl : R ≤ -w.im
  · exact le_max_of_le_right (le_max_of_le_left (by simpa using hB (-w) (by simpa using hBR.trans hl)))
  have hw : |w.im| ≤ R := abs_le.2 ⟨by linarith, le_of_not_ge hu⟩
  have hexp : b * |w.im| ≤ |b| * R :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  exact le_max_of_le_right (le_max_of_le_right ((hbound w).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC)))

/-- A polynomial factor in the growth bound leaves the strict angular frequency test
unchanged. The power-series bound for the exponential absorbs the polynomial into
half of the available exponent margin. -/
theorem entire_eq_of_periodic_of_polynomial_exponential_bound
    {F : ℂ → ℂ} {T b C : ℝ} (d : ℕ) (hT : 0 < T) (hb : b < 2 * Real.pi / T)
    (hC : 0 ≤ C) (hF : Differentiable ℂ F) (hp : Periodic F (T : ℂ))
    (hbound : ∀ z, ‖F z‖ ≤ C * (1 + |z.im|) ^ d * Real.exp (b * |z.im|))
    (z : ℂ) : F z = F 0 := by
  let δ := (2 * Real.pi / T - b) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hb)
  have hfreq : b + δ < 2 * Real.pi / T := by dsimp [δ]; linarith
  let D := (d.factorial : ℝ) / δ ^ d
  apply entire_eq_of_periodic_of_exponential_bound (C := C * D * Real.exp δ) hT hfreq hF hp _ z
  intro w
  let x := |w.im|
  have hx : 0 ≤ x := abs_nonneg _
  have hd : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr d.factorial_pos
  have hpow := (div_le_iff₀ hd).1
    (Real.pow_div_factorial_le_exp (δ * (1 + x)) (mul_nonneg hδ.le (by positivity)) d)
  rw [mul_pow, mul_comm (δ ^ d), ← le_div_iff₀ (pow_pos hδ d)] at hpow
  have hpoly : (1 + x) ^ d ≤ D * Real.exp (δ * (1 + x)) := by
    apply hpow.trans_eq
    dsimp [D]
    ring
  calc
    ‖F w‖ ≤ C * (1 + x) ^ d * Real.exp (b * x) := hbound w
    _ ≤ C * (D * Real.exp (δ * (1 + x))) * Real.exp (b * x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC) (Real.exp_nonneg _)
    _ = (C * D * Real.exp δ) * Real.exp ((b + δ) * x) := by
      rw [show δ * (1 + x) = δ + δ * x by ring, Real.exp_add,
        ← mul_assoc, ← mul_assoc, mul_assoc (C * D * Real.exp δ), ← Real.exp_add]
      congr 2
      ring

/-- The quarter-turn period rules out every nonzero angular mode under the envelope
`C (1 + |Im z|) exp(3 |Im z|)` of the separated-point angular growth estimate. -/
theorem entire_eq_of_quarterTurn_of_angular_bound {F : ℂ → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hF : Differentiable ℂ F) (hp : Periodic F ↑(Real.pi / 2))
    (hbound : ∀ z, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|))
    (z : ℂ) : F z = F 0 := by
  have hT : 0 < Real.pi / 2 := by positivity
  have hfreq : (3 : ℝ) < 2 * Real.pi / (Real.pi / 2) := by
    apply (lt_div_iff₀ hT).2
    linarith [Real.pi_pos]
  exact entire_eq_of_periodic_of_polynomial_exponential_bound 1 hT hfreq hC hF hp
    (by simpa only [pow_one] using hbound) z

end ConstructiveQFT.Model.Ising3D.ScalingLimit
