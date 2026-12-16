module

public import UniqueCFT.Lattice.Fusion.GhostField
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Linear response of a free auxiliary sign and of the ordinary sites.
Both signs of the second magnetic probe are handled by the same positive
majorant. The covariance inequality gives the cost of removing a probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion.Sign

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Mixing.Ghost IsingI.Shell

variable {V : Type*} [Fintype V] (J : V → V → ℝ) (h k : V → ℝ)

theorem mean_none :
    mean (join J k) (field h 0) none =
      (part J (h+k) - part J (h-k)) / (part J (h+k) + part J (h-k)) := by
  rw [mean_eq_bias, neg_zero, Real.exp_zero, one_mul, one_mul, Mixing.bias]

theorem mean_none_swap :
    mean (join J k) (field h 0) none = mean (join J h) (field k 0) none := by
  rw [mean_none, mean_none, add_comm h k, ← neg_sub h k, part_neg]

theorem mean_cross_swap (x : V) :
    mean (join J k) (field h 0) (some x) =
      correlation (join J h) (field k 0) (some x) none := by
  rw [mean_split, cross_split, mixture, mixture, add_comm h k, ← neg_sub h k, mean_neg,
    neg_neg, part_neg]

variable (hJ : ∀ i j, 0 ≤ J i j) (hh : 0 ≤ h) (hk : 0 ≤ k)

include hJ hh hk

theorem mean_none_le :
    mean (join J k) (field h 0) none ≤ ∑ i, h i * row J k i := by
  have hf : 0 ≤ field h 0 := by
    rintro (_|i)
    · exact le_rfl
    exact hh i
  refine (mean_le_row (join_nonneg hJ hk) hf none).trans ?_
  rw [row, Fintype.sum_option]
  simp [field]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hh i)
  rw [correlation_comm, cross_zero]
  exact mean_le_row hJ hk _

theorem abs_mean_le {f : V → ℝ} (hf : -(h+k) ≤ f) (hf' : f ≤ h+k) (x : V) :
    |mean J f x| ≤ row J (h+k) x := by
  have hu := mean_le_row hJ (add_nonneg hh hk) x
  have hl := mean_mono J hJ _ _ hf x
  rw [mean_neg] at hl
  exact abs_le.mpr ⟨(neg_le_neg hu).trans hl, (mean_mono J hJ _ _ hf' x).trans hu⟩

theorem abs_minus_le (x : V) : |mean J (h-k) x| ≤ row J (h+k) x := by
  refine abs_mean_le J h k hJ hh hk ?_ ?_ x
  · intro i
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
    linarith only [show 0 ≤ h i from hh i]
  · intro i
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith only [show 0 ≤ k i from hk i]

theorem mean_some_le (x : V) :
    mean (join J k) (field h 0) (some x) ≤ row J (h+k) x := by
  rw [mean_split]
  exact mixture_le _ _ _ (mean_le_row hJ (add_nonneg hh hk) x)
    ((le_abs_self _).trans (abs_minus_le J h k hJ hh hk x))

theorem cross_le (x : V) :
    correlation (join J k) (field h 0) (some x) none ≤ row J (h+k) x := by
  rw [cross_split]
  exact mixture_le _ _ _ (mean_le_row hJ (add_nonneg hh hk) x)
    ((neg_le_abs _).trans (abs_minus_le J h k hJ hh hk x))

theorem pair_le (x y : V) :
    correlation (join J k) (field h 0) (some x) (some y) ≤
      correlation J 0 x y + row J (h+k) x * row J (h+k) y := by
  have ha (f : V → ℝ) (hu : ∀ i, |mean J f i| ≤ row J (h+k) i) :
      correlation J f x y ≤ correlation J 0 x y + row J (h+k) x * row J (h+k) y := by
    have hp := (le_abs_self (mean J f x * mean J f y)).trans
      ((abs_mul _ _).le.trans (mul_le_mul (hu x) (hu y) (abs_nonneg _)
        ((abs_nonneg _).trans (hu x))))
    linarith only [covariance_le_zero_field J hJ f x y, hp]
  rw [pair_split]
  refine mixture_le _ _ _ (ha _ ?_) (ha _ (abs_minus_le J h k hJ hh hk))
  intro i
  rw [abs_of_nonneg (mean_nonneg J hJ _ (add_nonneg hh hk) _)]
  exact mean_le_row hJ (add_nonneg hh hk) i

theorem cross_le_removed (x : V) :
    correlation (join J k) (field h 0) (some x) none ≤
      mean J k x + row J (h+k) x * mean (join J k) (field h 0) none := by
  have hf : 0 ≤ field h 0 := by
    rintro (_|i)
    · exact le_rfl
    exact hh i
  have hc := covariance_le_zero_field _ (join_nonneg hJ hk) (field h 0) (some x) none
  rw [cross_zero] at hc
  have hp := mul_le_mul_of_nonneg_right (mean_some_le J h k hJ hh hk x)
    (mean_nonneg _ (join_nonneg hJ hk) _ hf none)
  linarith only [hc,hp]

end UniqueCFT.Fusion.Sign
end
