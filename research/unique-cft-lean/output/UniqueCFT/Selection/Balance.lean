module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous selection from a cumulative upper bound

The first reading need only be nonnegative. It need not be bounded
pointwise or uniformly continuous. Selecting late times when the two
readings are almost ordered makes both readings bounded on the sequence.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Set Filter MeasureTheory
open scoped Topology

variable {Y X : ℝ → ℝ} {K U : ℝ}

theorem late_small_of_integral {D : ℝ → ℝ}
    (h : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable D volume 0 T ∧ (∫ t in (0:ℝ)..T, D t) ≤ U)
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ t : ℝ, a ≤ t ∧ D t ≤ ε := by
  by_contra! hbad
  let B := ∫ t in (0:ℝ)..a, D t
  let T := a + (|U-B|+1)/ε
  have ht : a ≤ T := le_add_of_nonneg_right (by positivity)
  have hT := h T (ha.trans ht)
  have hi := (h a ha).1.symm.trans hT.1
  have h₁ := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_const (c := ε)) hi (fun t hm => (hbad t hm.1).le)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show T-a = (|U-B|+1)/ε by unfold T; ring, div_mul_cancel₀ _ hε.ne'] at h₁
  have he : B + (∫ t in a..T, D t) ≤ U := by
    rw [show B = ∫ t in (0:ℝ)..a, D t from rfl,
      intervalIntegral.integral_add_adjacent_intervals (h a ha).1 hi]
    exact hT.2
  linarith only [h₁, he, le_abs_self (U-B)]

theorem exists_balanced_readings (hy : ∀ t, 0 ≤ Y t) (hx : ∀ t, X t ∈ Icc 0 K)
    (h : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t => Y t - X t) volume 0 T ∧
      (∫ t in (0:ℝ)..T, Y t - X t) ≤ U) :
    ∃ (t : ℕ → ℝ) (y x : ℝ), Tendsto t atTop atTop ∧
      Tendsto (Y ∘ t) atTop (𝓝 y) ∧ Tendsto (X ∘ t) atTop (𝓝 x) ∧
      0 ≤ y ∧ y ≤ x ∧ x ≤ K := by
  have he (n : ℕ) : ∃ t : ℝ, n ≤ t ∧ Y t - X t ≤ 1/((n:ℝ)+1) :=
    late_small_of_integral h (Nat.cast_nonneg n) (by positivity)
  choose t ht ha using he
  have hu : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hb (n : ℕ) : Y (t n) ∈ Icc 0 (K+1) := by
    refine ⟨hy _, ?_⟩
    have hd : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_self zero_le_one
      (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    linarith only [ha n, hd, (hx (t n)).2]
  obtain ⟨y, hY, k, hk, hky⟩ := isCompact_Icc.tendsto_subseq (x := Y ∘ t) hb
  obtain ⟨x, hX, j, hj, hjx⟩ :=
    isCompact_Icc.tendsto_subseq (x := X ∘ t ∘ k) (fun _ => hx _)
  have hv := hk.tendsto_atTop.comp hj.tendsto_atTop
  have hly := hky.comp hj.tendsto_atTop
  refine ⟨t ∘ k ∘ j, y, x, hu.comp hv, hly, hjx, hY.1, sub_nonpos.mp ?_, hX.2⟩
  exact le_of_tendsto_of_tendsto' (hly.sub hjx)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hv) (fun n => ha (k (j n)))

end UniqueCFT.Selection
end
