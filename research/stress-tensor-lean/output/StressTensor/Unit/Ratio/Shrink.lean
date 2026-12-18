module

public import StressTensor.Unit.Ratio.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Power-law exterior radii. The two exponents left after paying the
volume loss have separate positivity conditions. The resolution error
may have an arbitrarily large coefficient at fixed h. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit.Ratio

open Filter
open scoped Topology

variable {s : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ → ℝ} {ω δ τ η : ℝ} {N : ℕ}

private theorem fit {h : ℝ} (hh : 0 < h) (hw : 2 * h^(1 - ω - η) ≤ 1) :
    2 * h^(1 - ω) ≤ h^η := by
  rw [Real.rpow_sub hh, ← mul_div_assoc, div_le_one (Real.rpow_pos_of_pos hh η)] at hw
  exact hw

theorem Width.fit (hw : Width s) (hδ : 0 < δ)
    (hgap : 0 < δ - ω * (3 + δ) - η * (3 + δ)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ R : ℝ in atTop, s h R * h^(-ω) ≤ h^η * R := by
  have hu : 0 < 1 - ω - η := by
    apply pos_of_mul_pos_left _ (by positivity : (0 : ℝ) ≤ 3 + δ)
    linarith only [hgap]
  have ht : Tendsto (fun h : ℝ => 2 * h^(1 - ω - η)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (small_power hu).const_mul 2
  filter_upwards [self_mem_nhdsWithin, hw, ht.eventually_le_const one_pos] with h hh hs ht'
  filter_upwards [eventually_gt_atTop 0, hs.2] with R hR he
  exact support_le hh hR he (Ratio.fit hh ht')

private theorem power_identity {h S : ℝ} (hh : 0 < h) :
    ((2:ℝ)^δ / (h^η)^(3 + δ)) * h^(δ - ω * (3 + δ)) +
      (h^(ω * ((N : ℝ) - 3)) + S^(-τ)) / (h^η)^3 =
    (2:ℝ)^δ * h^(δ - ω * (3 + δ) - η * (3 + δ)) +
      (h^(ω * ((N : ℝ) - 3) - 3 * η) + S^(-τ) / (h^η)^3) := by
  rw [← Real.rpow_mul hh.le, Real.rpow_sub hh (δ - ω * (3 + δ)),
    Real.rpow_sub hh (ω * ((N:ℝ) - 3)), mul_comm 3 η, Real.rpow_mul hh.le η 3,
    Real.rpow_ofNat, add_div, div_mul_eq_mul_div, mul_div_assoc]

theorem Estimate.shrinking (he : Estimate s E ω δ τ N) (hw : Width s)
    (hn : ∀ h R t, 0 ≤ E h R t) (hδ : 0 < δ) (hτ : 0 < τ)
    (hgap : 0 < δ - ω * (3 + δ) - η * (3 + δ))
    (htail : 0 < ω * ((N : ℝ) - 3) - 3 * η) :
    Tendsto (fun x : ℝ × ℝ => x.2^3 * E x.1 x.2 (x.1^η * x.2))
      ((𝓝[>] 0).curry atTop) (𝓝 0) := by
  have hf : Tendsto (Prod.fst : ℝ × ℝ → ℝ) ((𝓝[>] 0).curry atTop) (𝓝[>] 0) :=
    tendsto_fst.mono_left curry_le_prod
  have h₁ := ((small_power hgap).comp hf).const_mul ((2:ℝ)^δ)
  have h₂ := (small_power htail).comp hf
  have h₃ : Tendsto (fun x : ℝ × ℝ => s x.1 x.2 ^ (-τ) / (x.1^η)^3)
      ((𝓝[>] 0).curry atTop) (𝓝 0) := by
    refine Tendsto.curry (f := fun h R => s h R ^ (-τ) / (h^η)^3) ?_
    filter_upwards [hw] with h hh
    simpa only [Function.comp_apply, zero_div] using
      ((tendsto_rpow_neg_atTop hτ).comp hh.1).div_const ((h^η)^(3 : ℕ))
  obtain ⟨C, hC, hb⟩ := he
  have ht := (h₁.add (h₂.add h₃)).const_mul C
  rw [mul_zero, zero_add, zero_add, mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · apply eventually_curry_iff.mpr
    exact .of_forall fun h => (eventually_gt_atTop (0:ℝ)).mono fun R hR =>
      mul_nonneg (pow_nonneg hR.le _) (hn h R _)
  apply eventually_curry_iff.mpr
  filter_upwards [self_mem_nhdsWithin, hw, hb, hw.fit hδ hgap] with h hh hu hb' hr
  change 0 < h at hh
  filter_upwards [eventually_gt_atTop 0, hu.1.eventually (eventually_gt_atTop 0), hu.2, hb', hr]
    with R hR hs hs' hbound hside
  refine (mul_le_mul_of_nonneg_left (hbound _ hside) (pow_nonneg hR.le 3)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((scaled_bound hh hs hR (Real.rpow_pos_of_pos hh η) hδ hs').trans_eq (power_identity hh)) hC

/-- The same strict margins used for a fixed radius permit a power-law
shrinking radius chosen independently of the particular shell estimate. -/
theorem choose_shrink (hω : 0 < ω) (hδ : 0 < δ) (hN : 3 < N)
    (hgap : 0 < δ - ω * (3 + δ)) :
    ∃ η : ℝ, 0 < η ∧ 0 < δ - ω * (3 + δ) - η * (3 + δ) ∧
      0 < ω * ((N : ℝ) - 3) - 3 * η := by
  have ht : 0 < ω * ((N : ℝ) - 3) :=
    mul_pos hω (sub_pos.mpr (by exact_mod_cast hN))
  have hv : 0 < 3 + δ := by positivity
  let a := (δ - ω * (3 + δ)) / (3 + δ)
  let b := ω * ((N : ℝ) - 3) / 3
  have hx : 0 < min a b := lt_min (div_pos hgap hv) (div_pos ht (by norm_num))
  have he := half_lt_self hx
  refine ⟨min a b / 2, half_pos hx, sub_pos.mpr ((lt_div_iff₀ hv).mp
    (he.trans_le (min_le_left _ _))), sub_pos.mpr ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ (by norm_num : (0:ℝ) < 3)).mp (he.trans_le (min_le_right _ _))

end StressTensor.Unit.Ratio
end
