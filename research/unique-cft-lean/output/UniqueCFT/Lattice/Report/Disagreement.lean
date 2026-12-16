module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A deterministic substitute for a maximal coupling step. Equal
outcomes cost α. A mismatch can add at most d. A test bound η on the
next outcome consequently charges only η times the additional cost.
The two distributions may have different supports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open scoped Classical

variable {I : Type*} [Fintype I]
  {p q f g : I → ℝ} {α d η : ℝ}

private theorem upper_disagreement
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h₁ : ∑ i, p i = 1) (h₂ : ∑ i, q i = 1)
    (hd : 0 < d)
    (ht : ∀ u : I → ℝ, (∀ i, |u i| ≤ 1) →
      |(∑ i, p i * u i) - ∑ i, q i * u i| ≤ η)
    (hs : ∀ i, 0 < p i → 0 < q i → |f i - g i| ≤ α)
    (hm : ∀ i j, 0 < p i → 0 < q j → |f i - g j| ≤ α + d) :
    (∑ i, p i * f i) - ∑ i, q i * g i ≤ α + η * d := by
  have hn : ∃ i, 0 < q i := by
    by_contra! h
    have hle := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    linarith only [hle, h₂]
  let S := Finset.univ.filter fun i => 0 < q i
  have hS : S.Nonempty :=
    ⟨hn.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.choose_spec⟩⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image S g hS
  let u := fun i => if 0 < p i then max 0 (f i - g b - α) else 0
  have hub (i) : |u i| ≤ d := by
    unfold u
    split_ifs with hi
    · rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le hd.le (by
        linarith only [(abs_le.mp (hm i b hi (Finset.mem_filter.mp hb).2)).2])
    rw [abs_zero]
    exact hd.le
  have ht' := ht (fun i => u i / d) (fun i => by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    exact hub i)
  simp only [← mul_div_assoc, ← Finset.sum_div, ← sub_div, abs_div,
    abs_of_pos hd, div_le_iff₀ hd] at ht'
  have hleft : (∑ i, p i * f i) ≤ ∑ i, p i * (u i + (g b + α)) := by
    apply Finset.sum_le_sum
    intro i _
    rcases (hp i).eq_or_lt with h | h
    · simp [← h]
    apply mul_le_mul_of_nonneg_left _ h.le
    simp only [u, ite_eq_left h]
    linarith only [le_max_right (0 : ℝ) (f i - g b - α)]
  have hright : (∑ i, q i * (u i + g b)) ≤ ∑ i, q i * g i := by
    apply Finset.sum_le_sum
    intro i _
    rcases (hq i).eq_or_lt with h | h
    · simp [← h]
    have hbi := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    apply mul_le_mul_of_nonneg_left _ h.le
    unfold u
    split_ifs with hi
    · rw [← max_add_add_right]
      exact max_le (by simpa using hbi)
        (by linarith only [(abs_le.mp (hs i hi h)).2])
    simpa using hbi
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h₁, h₂, one_mul] at hleft hright
  linarith only [hleft, hright, (abs_le.mp ht').2]

theorem disagreement_bound
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h₁ : ∑ i, p i = 1) (h₂ : ∑ i, q i = 1)
    (hd : 0 < d)
    (ht : ∀ u : I → ℝ, (∀ i, |u i| ≤ 1) →
      |(∑ i, p i * u i) - ∑ i, q i * u i| ≤ η)
    (hs : ∀ i, 0 < p i → 0 < q i → |f i - g i| ≤ α)
    (hm : ∀ i j, 0 < p i → 0 < q j → |f i - g j| ≤ α + d) :
    |(∑ i, p i * f i) - ∑ i, q i * g i| ≤ α + η * d := by
  refine abs_sub_le_iff.mpr ⟨upper_disagreement hp hq h₁ h₂ hd ht hs hm, ?_⟩
  exact upper_disagreement hq hp h₂ h₁ hd
    (fun u hu => (abs_sub_comm _ _).trans_le (ht u hu))
    (fun i hi hj => (abs_sub_comm _ _).trans_le (hs i hj hi))
    (fun i j hi hj => (abs_sub_comm _ _).trans_le (hm j i hj hi))

end UniqueCFT.Report
end
