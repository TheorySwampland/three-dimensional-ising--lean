module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Circle.Integral
import Mathlib.Tactic.Positivity

/-! To absorb the polynomial singularity at the real axis, multiply by
a power of the quadratic with roots at the two real points on the circle.
The extra power makes both boundary values zero for every term. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Side

open Set Metric Filter Complex
open scoped Topology ComplexConjugate

namespace Circle

variable {R : ℝ} {z : ℂ}

def weight (R : ℝ) (N : ℕ) (z : ℂ) := (z ^ 2 - (R : ℂ) ^ 2) ^ (N + 1)

theorem weight_ne (N : ℕ) (hz : ‖z‖ < R) : weight R N z ≠ 0 := by
  refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
  intro h
  have he := congrArg norm h
  have hR := (norm_nonneg z).trans hz.le
  rw [norm_pow, norm_pow, norm_real, Real.norm_of_nonneg hR] at he
  exact ((sq_lt_sq₀ (norm_nonneg z) hR).mpr hz).ne he

theorem norm_weight (N : ℕ) (hz : ‖z‖ = R) :
    ‖weight R N z‖ = (2 * R) ^ (N + 1) * |z.im| ^ (N + 1) := by
  have he : z ^ 2 - (R : ℂ) ^ 2 = z * ((↑(2 * z.im) : ℂ) * I) := by
    rw [← sub_conj, mul_sub, mul_conj, normSq_eq_norm_sq, hz, ofReal_pow, sq z]
  have hm : ‖z ^ 2 - (R : ℂ) ^ 2‖ = (2 * R) * |z.im| := by
    rw [he, norm_mul, hz, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos zero_lt_two]
    ac_rfl
  rw [weight, norm_pow, hm, mul_pow]

theorem weight_zero (N : ℕ) (hz : ‖z‖ = R) (h₀ : z.im = 0) :
    weight R N z = 0 := by
  apply norm_eq_zero.mp
  simp [norm_weight N hz, h₀]

end Circle

open Circle

/-- A polynomial bound in inverse distance to the real line suffices to
continue an off-axis pointwise limit through the real diameter. -/
theorem extend_of_limit {G : ℂ → ℂ} {u : ℕ → ℂ → ℂ} {r C : ℝ} {N : ℕ}
    (hr : 0 < r) (hc : 0 ≤ C)
    (hu : ∀ n, DifferentiableOn ℂ (u n) (ball 0 r))
    (hb : ∀ (n : ℕ) (z : ℂ), ‖z‖ < r → z.im ≠ 0 → ‖u n z‖ ≤ C * (|z.im| ^ N)⁻¹)
    (ht : ∀ z : ℂ, ‖z‖ < r → z.im ≠ 0 → Tendsto (fun n => u n z) atTop (𝓝 (G z))) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 (r / 2)) ∧
      ∀ z : ℂ, ‖z‖ < r / 2 → z.im ≠ 0 → H z = G z := by
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hr' : R < r := half_lt_self hr
  have hw : Differentiable ℂ (weight R N) := by
    unfold weight
    fun_prop
  let v (n : ℕ) (z : ℂ) := weight R N z * u n z
  have hv (n : ℕ) : DifferentiableOn ℂ (v n) (closedBall 0 R) :=
    hw.differentiableOn.mul ((hu n).mono (closedBall_subset_ball hr'))
  have hbound (n : ℕ) (z : ℂ) (hz : ‖z‖ = R) :
      ‖v n z‖ ≤ (2 * R) ^ (N + 1) * C * R := by
    dsimp only [v]
    by_cases h₀ : z.im = 0
    · rw [weight_zero N hz h₀, zero_mul, norm_zero]
      positivity
    rw [norm_mul, norm_weight N hz]
    have hp : 0 ≤ (2 * R) ^ (N + 1) * |z.im| ^ (N + 1) := by positivity
    refine (mul_le_mul_of_nonneg_left (hb n z (hz.trans_lt hr') h₀) hp).trans ?_
    have hpow : |z.im| ^ N ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr h₀)
    calc
      _ = (2 * R) ^ (N + 1) * C * |z.im| * (|z.im| ^ N * (|z.im| ^ N)⁻¹) := by
        rw [pow_succ |z.im|]
        ac_rfl
      _ ≤ (2 * R) ^ (N + 1) * C * R := by
        rw [mul_inv_cancel₀ hpow, mul_one]
        exact mul_le_mul_of_nonneg_left ((abs_im_le_norm z).trans_eq hz) (by positivity)
  have hlim (z : ℂ) (hz : ‖z‖ = R) :
      Tendsto (fun n => v n z) atTop (𝓝 (weight R N z * G z)) := by
    by_cases h₀ : z.im = 0
    · simp only [v, weight_zero N hz h₀, zero_mul]
      exact tendsto_const_nhds
    exact (ht z (hz.trans_lt hr') h₀).const_mul (weight R N z)
  obtain ⟨g, hg, hg'⟩ := limit_of_boundary (f := fun z => weight R N z * G z) hR hv hbound hlim
  refine ⟨fun z => g z / weight R N z, hg.div hw.differentiableOn ?_, ?_⟩
  · exact fun _ hz => weight_ne N (by simpa only [mem_ball, dist_zero_right] using hz)
  intro z hz h₀
  have he := tendsto_nhds_unique (hg' z hz) ((ht z (hz.trans hr') h₀).const_mul (weight R N z))
  change g z / weight R N z = G z
  rw [he, mul_div_cancel_left₀ _ (weight_ne N hz)]

end StressTensor.IsingIII.WardCharge.Observable.Local.Side
end
