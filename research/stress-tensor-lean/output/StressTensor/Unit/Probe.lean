module

public import StressTensor.Unit.Drift
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extraction of the measured increment bound from the affine comparison.
The normed estimate applies to the outer projections themselves. If one
fixed exterior measurement is nonzero, it already supplies both the
lower bound and the sign of the calibration. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c L : ℝ → ℝ} {X : ℝ → ℝ → E} {Y : ℝ → E} {τ M N κ : ℝ}

/-- `X R S` uses the window at radius R and the affine cells built at S.
The raw window `Y R` is the same for all S in the doubling interval. -/
structure Comparison (X : ℝ → ℝ → E) (Y : ℝ → E) (c : ℝ → ℝ) (τ M N : ℝ) : Prop where
  change_nonneg : 0 ≤ M
  error_nonneg : 0 ≤ N
  change : ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
    ‖X R S - X R R‖ ≤ M * R ^ (-τ)
  error : ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
    ‖X R S - c S • Y R‖ ≤ N * R ^ (-τ)

theorem Comparison.increment (h : Comparison X Y c τ M N)
    (hκ : 0 < κ) (hY : ∀ᶠ R in atTop, κ * L R ≤ ‖Y R‖) :
    ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
      |c S - c R| * L R ≤ ((M + 2 * N) / κ) * R ^ (-τ) := by
  filter_upwards [h.change, h.error, hY, eventually_ge_atTop 0] with R hc he hy hr S hs hs'
  have h₁ := he R le_rfl (by linarith only [hr])
  have h₂ := he S hs hs'
  have ht : ‖c S • Y R - c R • Y R‖ ≤ (M + 2 * N) * R ^ (-τ) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (X R S) _).trans ?_
    have hg := norm_sub_le_norm_sub_add_norm_sub (X R S) (X R R) (c R • Y R)
    rw [norm_sub_rev (c S • Y R)]
    linarith only [hg, h₁, h₂, hc S hs hs']
  rw [← sub_smul, norm_smul, Real.norm_eq_abs] at ht
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ, mul_assoc, mul_comm (L R)]
  exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans ht

/-- After identifying the limiting product, the affine estimates (4),
(5) and the lower bound (6) yield a single strictly positive constant. -/
theorem Comparison.fixed (h : Comparison X Y c τ M N) (hτ : 0 < τ)
    (hL : ∀ᶠ R in atTop, 0 < L R)
    (hκ : 0 < κ) (hY : ∀ᶠ R in atTop, κ * L R ≤ ‖Y R‖)
    (hprod : Tendsto (fun R => c R * L R) atTop (𝓝 (-1))) :
    ∃ ℓ, Fixed c L τ ℓ :=
  fixed_of_increment hτ (div_nonneg
    (add_nonneg h.change_nonneg (mul_nonneg (by norm_num) h.error_nonneg)) hκ.le)
    hL hprod (h.increment hκ hY)

variable {A : ℝ → ℝ → ℝ} {Z : ℝ → ℝ} {a : ℝ}

/-- One nonvanishing scalar response in the measured units gives an
eventual lower bound for the corresponding raw window. -/
theorem probe_lower (hL : ∀ᶠ R in atTop, 0 < L R) (ha : a ≠ 0)
    (hy : Tendsto (fun R => Z R / L R) atTop (𝓝 (-a))) :
    ∀ᶠ R in atTop, |a| / 2 * L R ≤ ‖Z R‖ := by
  have ht := hy.abs
  rw [abs_neg] at ht
  filter_upwards [hL, ht.eventually_const_le (half_lt_self (abs_pos.mpr ha))] with R hR he
  rw [abs_div, abs_of_pos hR] at he
  rw [Real.norm_eq_abs]
  exact (le_div_iff₀ hR).mp he

/-- At a nonzero reading, the ratio of the two responses identifies
the product without a subsequence or a choice of a dual test per limit. -/
theorem Comparison.product_of_readout (h : Comparison A Z c τ M N) (hτ : 0 < τ)
    (ha : a ≠ 0)
    (hx : Tendsto (fun R => A R R) atTop (𝓝 a))
    (hy : Tendsto (fun R => Z R / L R) atTop (𝓝 (-a))) :
    Tendsto (fun R => c R * L R) atTop (𝓝 (-1)) := by
  have ht : Tendsto (fun R : ℝ => N * R ^ (-τ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hτ).const_mul N
  have he : Tendsto (fun R => c R * Z R) atTop (𝓝 a) := by
    refine hx.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht)
    filter_upwards [h.error, eventually_ge_atTop 0] with R hR hr
    rw [dist_eq_norm]
    exact hR R le_rfl (by linarith only [hr])
  have hs := he.div hy (neg_ne_zero.mpr ha)
  rw [div_neg, div_self ha] at hs
  refine hs.congr' ?_
  filter_upwards [hy.eventually_ne (neg_ne_zero.mpr ha)] with R hz
  have hZ : Z R ≠ 0 := left_ne_zero_of_mul (by simpa only [← div_eq_mul_inv] using hz :
    Z R * (L R)⁻¹ ≠ 0)
  rw [Pi.div_apply, div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ hZ]

theorem Comparison.product (h : Comparison A Z c τ M N) (hτ : 0 < τ)
    (_hL : ∀ᶠ R in atTop, 0 < L R) (ha : a ≠ 0)
    (hx : Tendsto (fun R => A R R) atTop (𝓝 a))
    (hy : Tendsto (fun R => Z R / L R) atTop (𝓝 (-a))) :
    Tendsto (fun R => c R * L R) atTop (𝓝 (-1)) :=
  h.product_of_readout hτ ha hx hy

theorem Comparison.fixed_of_probe (h : Comparison A Z c τ M N) (hτ : 0 < τ)
    (hL : ∀ᶠ R in atTop, 0 < L R) (ha : a ≠ 0)
    (hx : Tendsto (fun R => A R R) atTop (𝓝 a))
    (hy : Tendsto (fun R => Z R / L R) atTop (𝓝 (-a))) :
    ∃ ℓ, Fixed c L τ ℓ :=
  h.fixed hτ hL (half_pos (abs_pos.mpr ha)) (probe_lower hL ha hy)
    (h.product hτ hL ha hx hy)

end StressTensor.Unit
end
