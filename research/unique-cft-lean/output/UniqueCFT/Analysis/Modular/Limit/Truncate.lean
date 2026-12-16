module

public import UniqueCFT.Analysis.Modular.Inclusion.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded strong modular derivative controls every clipped
generator, including its action outside the low-frequency window.
The clipping bound is uniform in the standard subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Complex
open scoped Real Topology InnerProductSpace

private theorem frequency_reflect (n : ℕ) (s : ℝ) : frequency n (1 - s) = -frequency n s := by
  rw [frequency, frequency, sub_sub_cancel, ← neg_div, neg_sub]

private theorem frequency_below {n : ℕ} {s : ℝ} (hs : s ≤ threshold n) :
    frequency n s = -level n := by
  have hl : clip n s = threshold n := max_eq_left ((min_le_left _ _).trans hs)
  have hu : clip n (1-s) = 1-threshold n := by
    rw [clip,min_eq_right (sub_le_sub_left hs _),max_eq_right (by linarith [threshold_le n])]
  rw [frequency,hl,hu,← neg_sub,log_threshold,neg_div,mul_div_cancel_right₀ _ (by positivity)]

theorem frequency_at_one (n : ℕ) : frequency n 1 = level n := by
  have h := frequency_reflect n 0
  rwa [sub_zero,frequency_below (threshold_pos n).le,neg_neg] at h

private theorem frequency_decrease {n m : ℕ} (hn : n ≤ m) {s : ℝ} (hs : s ≤ threshold n) :
    frequency m s ≤ frequency n s := by
  have ht := threshold_antitone hn
  have h₁ : clip m s ≤ threshold n := max_le ht ((min_le_left _ _).trans hs)
  have h₂ : 1 - threshold n ≤ clip m (1-s) :=
    le_max_of_le_right (le_min (sub_le_sub_left hs _) (sub_le_sub_left ht _))
  rw [frequency_below hs,frequency, div_le_iff₀ (by positivity),neg_mul,
    ← log_threshold,neg_sub]
  exact sub_le_sub (Real.log_le_log (clip_pos m _) h₁)
    (Real.log_le_log (by linarith [threshold_le n]) h₂)

theorem frequency_sq_mono {n m : ℕ} (hn : n ≤ m) (s : ℝ) :
    frequency n s * frequency n s ≤ frequency m s * frequency m s := by
  have hl (u : ℝ) (hu : u ≤ threshold n) :
      frequency n u * frequency n u ≤ frequency m u * frequency m u := by
    have hd := frequency_decrease hn hu
    have hp : frequency n u ≤ 0 := by rw [frequency_below hu]; exact neg_nonpos.mpr (level_pos _).le
    nlinarith only [hd,hp]
  rcases le_or_gt s (threshold n) with hs | hs
  · exact hl s hs
  rcases le_or_gt (1-s) (threshold n) with hu | hu
  · simpa only [frequency_reflect, neg_mul_neg] using hl (1-s) hu
  have hc (k : ℕ) (hk : n ≤ k) : clip k s = s ∧ clip k (1-s) = 1-s := by
    have ht := threshold_antitone hk
    constructor <;> rw [clip,min_eq_left (by linarith),max_eq_right (by linarith)]
  rw [frequency,frequency,(hc m hn).1,(hc n le_rfl).1,(hc m hn).2,(hc n le_rfl).2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace E} {x y : E}

theorem generator_norm_mono (S : StandardSubspace E) {n m : ℕ} (hn : n ≤ m) (x : E) :
    ‖generator S n x‖ ≤ ‖generator S m x‖ := by
  have hp : 0 ≤ generator S m * generator S m - generator S n * generator S n := by
    unfold generator
    rw [← cfc_mul _ _ _ (frequency_continuous _).continuousOn (frequency_continuous _).continuousOn,
      ← cfc_mul _ _ _ (frequency_continuous _).continuousOn (frequency_continuous _).continuousOn,
      ← cfc_sub _ _ _ (by fun_prop) (by fun_prop)]
    exact cfc_nonneg (fun s _ => sub_nonneg.mpr (frequency_sq_mono hn s))
  have hh := (ContinuousLinearMap.nonneg_iff_isPositive.mp hp).re_inner_nonneg_left x
  change 0 ≤ (⟪(generator S m * generator S m - generator S n * generator S n) x,x⟫_ℂ).re at hh
  have hm (k : ℕ) := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (generator_selfAdjoint S k)).apply_clm
  rw [sub_apply,inner_sub_left,mul_apply_eq_comp,mul_apply_eq_comp,hm,hm n,sub_re] at hh
  change 0 ≤ RCLike.re ⟪generator S m x,generator S m x⟫_ℂ -
    RCLike.re ⟪generator S n x,generator S n x⟫_ℂ at hh
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq, sub_nonneg] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

theorem motion_low_apply (S : StandardSubspace E) (n : ℕ) (t : ℝ) (x : E) :
    low S n (motion S t x) = motion S t (low S n x) :=
  tendsto_nhds_unique (((low S n).continuous.tendsto _).comp (tendsto_orbit S t x))
    ((tendsto_orbit S t (low S n x)).congr fun m => DFunLike.congr_fun (approx_commute S m n t).eq x)

theorem derivative_low (h : HasDerivAt (fun t => motion S t x) y 0) (n : ℕ) :
    low S n y = I • generator S n (low S n x) := by
  have hh := ((low S n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => low S n (motion S t x)) (low S n y) 0 at hh
  simp_rw [motion_low_apply,motion_low] at hh
  exact hh.unique (approx_derivative S n (low S n x))

theorem generator_norm_le_derivative (h : HasDerivAt (fun t => motion S t x) y 0) (n : ℕ) :
    ‖generator S n x‖ ≤ ‖y‖ := by
  refine le_of_tendsto (((generator S n).continuous.continuousAt.tendsto.comp
    (low_tendsto S x)).norm) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have hh := UniqueCFT.Modular.Inclusion.low_contract S m y
  rw [derivative_low h, norm_smul, norm_I, one_mul] at hh
  exact (generator_norm_mono S hm _).trans hh

end UniqueCFT.Modular
end
