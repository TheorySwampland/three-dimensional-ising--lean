module

public import UniqueCFT.Observation.Sum
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Core cell estimates from the outer-to-inner dyadic decomposition.
The last, overlapping ball uses only a size estimate. The reflection and
mixing inequalities are applied exclusively to well-separated shells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

/-- A sequence of outer cutoffs telescopes without any infinite series.
The terminal radius is twice the reciprocal of the last dyadic scale. -/
theorem annulus_sum (f : ℝ → ℝ) (k : ℕ) :
    ∑ i : Fin k, (f (1 / layerRadius i.val) - f (2 * (1 / layerRadius i.val))) =
      f (2 / layerRadius k) - f 2 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i => f (1 / layerRadius i) - f (2 * (1 / layerRadius i)))]
  induction k with
  | zero => simp [layerRadius]
  | succ k ih =>
    have hp := zero_lt_one.trans_le (layerRadius_one_le k)
    have he : 2 / layerRadius (k + 1) = 1 / layerRadius k := by
      rw [show layerRadius (k + 1) = layerRadius k * 2 from pow_succ (2 : ℝ) k]
      field_simp
    rw [Finset.sum_range_succ, ih, he, show 2 * (1 / layerRadius k) = 2 / layerRadius k by ring]
    ring

namespace Scale

variable {s : Scale} {B C A σ : ℝ} {z : Cell}

/-- Only finitely many truncated tests are used at fixed parameters.
Their radii are at least one grid width, as required for the white noise bound. -/
def TestRadius (s : Scale) (u : ℝ) : Prop :=
  s.ratio ≤ u ∧ ∃ k : ℕ, u = 2 / layerRadius k

namespace TestRadius

variable {u : ℝ}

theorem pos (hu : s.TestRadius u) : 0 < u := s.ratio_pos.trans_le hu.1

theorem mesh_le (hu : s.TestRadius u) : 1 / s.N ≤ u :=
  (div_le_div_of_nonneg_right s.hM s.N_pos.le).trans hu.1

theorem le_two (hu : s.TestRadius u) : u ≤ 2 := by
  obtain ⟨k, hk⟩ := hu.2
  rw [hk]
  exact div_le_self (by norm_num) (layerRadius_one_le k)

theorem two (s : Scale) : s.TestRadius 2 :=
  ⟨s.ratio_le_one.trans (by norm_num), 0, by simp [layerRadius]⟩

theorem double (hu : s.TestRadius u) (h : u ≤ 1) : s.TestRadius (2 * u) := by
  refine ⟨hu.1.trans (by linarith [hu.pos]), ?_⟩
  obtain ⟨k, rfl⟩ := hu.2
  cases k with
  | zero => norm_num [layerRadius] at h
  | succ k =>
    refine ⟨k, ?_⟩
    rw [show layerRadius (k + 1) = layerRadius k * 2 from pow_succ (2 : ℝ) k]
    have := zero_lt_one.trans_le (layerRadius_one_le k)
    field_simp

end TestRadius

private theorem annulus_count (s : Scale) {k : ℕ} (hk : layerRadius k ≤ 2 * s.N) :
    (k : ℝ) + 1 ≤ (layerCountFactor + 1) * (1 + Real.log s.N) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN := Real.log_nonneg s.hN
  have h := Real.log_le_log (zero_lt_one.trans_le (layerRadius_one_le k)) hk
  unfold layerRadius at h
  rw [Real.log_pow, Real.log_mul (by norm_num) s.N_pos.ne'] at h
  have hk' : (k : ℝ) ≤ 1 + Real.log s.N / Real.log 2 := by
    rw [← sub_le_iff_le_add', le_div_iff₀ h2]
    linarith only [h]
  unfold layerCountFactor
  rw [div_eq_mul_inv] at hk'
  linarith only [hk', hN, (inv_pos.mpr h2).le]

/-- Stop before the first shell narrower than C times the localization
radius. The case of no shell is included. -/
theorem annulus_depth (s : Scale) (hC : 1 ≤ C) :
    ∃ k : ℕ, (k : ℝ) + 1 ≤ (layerCountFactor + 1) * (1 + Real.log s.N) ∧
      s.TestRadius (2 / layerRadius k) ∧ 2 / layerRadius k ≤ 2 * C * s.ratio ∧
      ∀ i : Fin k, C * s.ratio ≤ 1 / layerRadius i.val := by
  have hρ := s.ratio_pos
  have hC0 := zero_lt_one.trans_le hC
  have ht := mul_pos hC0 hρ
  by_cases h : C * s.ratio ≤ 2
  · obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div ht).mpr h)
      (by norm_num : (1 : ℝ) < 2)
    change layerRadius k ≤ 2 / (C * s.ratio) at hk
    have hden : 1 / s.N ≤ C * s.ratio := by
      apply le_trans _ (le_mul_of_one_le_left hρ.le hC)
      exact div_le_div_of_nonneg_right s.hM s.N_pos.le
    have hn : layerRadius k ≤ 2 * s.N := by
      have hp := s.N_pos
      exact (hk.trans (div_le_div_of_nonneg_left (by norm_num)
        (div_pos zero_lt_one hp) hden)).trans_eq (by field_simp)
    refine ⟨k, s.annulus_count hn, ⟨?_, k, rfl⟩, ?_, ?_⟩
    · rw [le_div_iff₀ ht] at hk
      apply (le_div_iff₀ (zero_lt_one.trans_le (layerRadius_one_le k))).mpr
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hρ.le hC)
        (zero_le_one.trans (layerRadius_one_le k))).trans
        ((mul_comm _ _).le.trans hk)
    · rw [pow_succ, div_lt_iff₀ ht] at hk'
      apply (div_le_iff₀ (zero_lt_one.trans_le (layerRadius_one_le k))).mpr
      exact hk'.le.trans_eq (by unfold layerRadius; ring)
    · intro i
      have hi : layerRadius i.val * 2 ≤ layerRadius k := by
        unfold layerRadius
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) i.isLt
      have h' := (le_div_iff₀ ht).mp (hi.trans hk)
      apply (le_div_iff₀ (zero_lt_one.trans_le (layerRadius_one_le i.val))).mpr
      linarith only [h']
  · refine ⟨0, s.annulus_count (by simp only [layerRadius, pow_zero]; linarith [s.hN]), ?_, ?_,
      fun i => Fin.elim0 i⟩
    · simpa [layerRadius] using TestRadius.two s
    simp only [layerRadius, pow_zero, div_one]
    linarith only [h]

/-- Build the finite core certificate from covariance estimates for a
truncated test f. At u = 2 the test is completely removed. -/
theorem controlled_core_of_annuli
    (hC : 1 ≤ C) (hβ : 0 ≤ s.β) (hA : 0 ≤ A)
    (hbudget : A * (2 * C) ^ s.β ≤ B) (hcount : layerCountFactor + 1 ≤ B)
    (f : ℝ → ℝ) (hf : f 2 = 0)
    (hball : ∀ u : ℝ, s.TestRadius u →
      |z.corrected - f u| ≤ A * s.strength 1 * u ^ s.β)
    (hshell : ∀ u : ℝ, s.TestRadius u → C * s.ratio ≤ u → u ≤ 1 →
      |f u - f (2 * u)| ≤ B * s.strength 1 * ((s.ratio / u) ^ (s.q + σ) * u ^ s.β)) :
    s.ControlledCore B σ z := by
  obtain ⟨k, hk, hu2, ht, hu⟩ := s.annulus_depth hC
  let u := fun i : Fin k => 1 / layerRadius i.val
  let w := fun i => f (u i) - f (2 * u i)
  have hp := zero_lt_one.trans_le (layerRadius_one_le k)
  refine ⟨k, u, w, z.corrected - f (2 / layerRadius k), ?_, ?_, ?_, ?_⟩
  · have he : ∑ i, w i = f (2 / layerRadius k) := by
      simpa only [hf, sub_zero] using annulus_sum f k
    rw [he, sub_add_cancel]
  · exact hk.trans (mul_le_mul_of_nonneg_right hcount
      (add_nonneg zero_le_one (Real.log_nonneg s.hN)))
  · have hc := zero_lt_one.trans_le hC
    have hr := s.ratio_pos
    have hstrength := s.strength_pos zero_lt_one
    apply (hball _ hu2).trans
    calc
      _ ≤ A * s.strength 1 * (2 * C * s.ratio) ^ s.β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht hβ) (by positivity)
      _ = A * (2 * C) ^ s.β * s.strength 1 * s.ratio ^ s.β := by
        rw [Real.mul_rpow (by positivity) hr.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbudget hstrength.le) (by positivity)
  · intro i
    have h1 : u i ≤ 1 := div_le_self zero_le_one (layerRadius_one_le _)
    have hρ := (le_mul_of_one_le_left s.ratio_pos.le hC).trans (hu i)
    have htest : s.TestRadius (u i) := by
      refine ⟨hρ, i.val + 1, ?_⟩
      rw [show layerRadius (i.val + 1) = layerRadius i.val * 2 from pow_succ (2 : ℝ) i.val]
      have := zero_lt_one.trans_le (layerRadius_one_le i.val)
      dsimp [u]
      field_simp
    exact ⟨hρ, h1, hshell _ htest (hu i) h1⟩

end Scale
end UniqueCFT.Observation
end
