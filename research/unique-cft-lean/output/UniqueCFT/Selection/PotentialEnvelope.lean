module

public import UniqueCFT.Selection.FiniteArm.Transport
public import UniqueCFT.Selection.PotentialEnergy
import Mathlib.Tactic.Linarith

/-! An affine bound for the full angular work and the finite-arm
envelope. It follows from the two-radius transport inequality alone:
at sufficiently small apertures one half of its positive slope is
enough to absorb the aperture error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Filter Set Real
open scoped Topology

variable {P : AngularProfile} {S W : ℝ → ℝ → ℝ} {x J : ℝ → ℝ}
  {B D K c r ε t : ℝ}

theorem Transport.envelope_pos (h : Transport P S x J W B D K c r)
    (hJ : 0 ≤ J 0) : 0 < B := by
  rcases h.envelope.eq_or_lt with hb | hb
  · have hs := h.dominates P.η ⟨P.bounds.scale, le_rfl⟩ 0 P.a ⟨le_rfl, P.bounds.width.le⟩
    rw [← hb, zero_mul] at hs
    linarith only [hs, hJ]
  · exact hb

/-- Each of the two shifted slope readings pays for the same envelope. -/
theorem Transport.paired_bound (h : Transport P S x J W B D K c r)
    (hε : ε ∈ Ioc 0 P.η) (t : ℝ) :
    2 * (1 + J t) - 2 * B * (1 + D) ≤
      B * ∫ z, paired S x ε t z ∂labelSquare P.a P.b := by
  have := labelSquare.probability P.bounds.width
  have hi := h.integrable ε hε t
  have he := integral_mono_ae
    (integrable_const (2 * (1 + J t) - 2 * B * (1 + D))) (hi.const_mul B) (by
      filter_upwards [labelSquare.interior P.a P.b] with z hz
      have hpt (u : ℝ) (hu : u ∈ Ioo P.a P.b) := h.dominates ε hε t u (Ioo_subset_Icc_self hu)
      unfold paired
      linarith only [hpt _ hz.1, hpt _ hz.2,
        mul_le_mul_of_nonneg_left (h.bounded (t + z.1)) h.envelope,
        mul_le_mul_of_nonneg_left (h.bounded (t + z.2)) h.envelope])
  rw [integral_const, probReal_univ, one_smul, integral_const_mul] at he
  exact he

/-- At a small enough aperture the derivative pays for both W and J.
Neither the raw lattice slope nor the value of the potential is bounded
pointwise in this argument. -/
theorem Transport.energy_at (h : Transport P S x J W B D K c r)
    (hJ : 0 ≤ J t) (hε : ε ∈ Ioc 0 P.η) (he : K * ε ^ r * B ≤ π / 2) :
    min (π / 2) (B * c) * (W ε t + J t) ≤ π * B * (1 + D) + B * deriv (P.read ε) t := by
  have h₁ := mul_le_mul_of_nonneg_left (h.paired_bound hε t) (half_pos pi_pos).le
  have h₂ := mul_le_mul_of_nonneg_left (h.derivative ε hε t) h.envelope
  have h₃ := mul_le_mul_of_nonneg_right he (add_nonneg zero_le_one hJ)
  have h₄ := mul_le_mul_of_nonneg_right (min_le_left (π / 2) (B * c)) hJ
  have h₅ := mul_le_mul_of_nonneg_right (min_le_right (π / 2) (B * c)) (h.nonneg ε hε t)
  have h₆ := mul_nonneg h.envelope (mul_nonneg P.speed.le
    (P.bounds.penalty_nonneg P.density.pos P.kernel hε t))
  change 0 ≤ B * (P.v * P.penalty ε t) at h₆
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, pi_pos]

theorem scale_power_tendsto_zero (P : AngularProfile) (hr : 0 < r) :
    Tendsto (fun i => P.scale i ^ r) atTop (𝓝 0) := by
  have hq : Real.exp (-(P.v * r)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos P.speed hr))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hq).const_mul (P.η ^ r)
  rw [mul_zero] at ht
  exact ht.congr fun i => (scale_power P r i).symm

/-- Uniform affine budget for every sufficiently fine table and all
times. No small-derivative sequence is required. -/
theorem Transport.energy (h : Transport P S x J W B D K c r) (hJ : ∀ t, 0 ≤ J t) :
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ ∀ᶠ i in atTop, ∀ t : ℝ,
      W (P.scale i) t + J t ≤ X + Y * deriv (P.table i) t := by
  let g := min (π / 2) (B * c)
  have hB := h.envelope_pos (hJ 0)
  have hg : 0 < g := lt_min (half_pos pi_pos) (mul_pos hB h.gain)
  have hD := h.strip
  have he := ((scale_power_tendsto_zero P h.exponent).const_mul K).mul_const B
  rw [mul_zero, zero_mul] at he
  refine ⟨π * B * (1 + D) / g, B / g, by positivity, by positivity, ?_⟩
  filter_upwards [he.eventually (ge_mem_nhds (half_pos pi_pos))] with i hi
  intro t
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hg, mul_comm _ g]
  exact h.energy_at (hJ _) (P.admissible i) hi

end UniqueCFT.Selection.FiniteArm
end
