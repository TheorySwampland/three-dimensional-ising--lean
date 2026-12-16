module

public import IsingI.Harnack.Scale

/-! Replacement of an intermediate prediction radius by the original
radius in the one-spin mirror estimate. The finitely many short scales
can be treated directly by the deterministic bound two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror.Cover

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack IsingI.BoxHit

/-- The mirror cost changes by at most a fixed factor under a bounded
increase of the radius. -/
theorem exists_step_cost (ν : CriticalState) (b : ℕ) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ r t : ℕ, 0 < r → r ≤ t → t ≤ 2 * b * r →
      Real.sqrt (density ν r) / (r : ℝ) ≤ A * Real.sqrt (density ν t) / (t : ℝ) := by
  obtain ⟨K, hK, h⟩ := density_scale ν
  refine ⟨Real.sqrt K * (2 * (b : ℝ))^2, by positivity, ?_⟩
  intro r t hr hrt ht
  have ht₀ := hr.trans_le hrt
  have hm : (r : ℝ) * Real.sqrt (density ν r) ≤
      Real.sqrt K * (t : ℝ) * Real.sqrt (density ν t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (density_pos ν hr).le,
      Real.sq_sqrt (density_pos ν ht₀).le, Real.sq_sqrt hK.le, mul_assoc]
    exact h r t hr hrt
  have hc : (t : ℝ)^2 ≤ (2 * (b : ℝ))^2 * (r : ℝ)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht) _
  calc
    _ = (r : ℝ) * Real.sqrt (density ν r) / (r : ℝ)^2 := by field_simp
    _ ≤ Real.sqrt K * (t : ℝ) * Real.sqrt (density ν t) / (r : ℝ)^2 :=
      div_le_div_of_nonneg_right hm (sq_nonneg _)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hc
        (show 0 ≤ Real.sqrt K * Real.sqrt (density ν t) by positivity)]

theorem exists_short_cost (ν : CriticalState) (L : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, 0 < t → t < L →
      2 ≤ B * Real.sqrt (density ν t) / (t : ℝ) := by
  let cost (t : ℕ) := 2 * (t : ℝ) / Real.sqrt (density ν t)
  have hn (t : ℕ) (_ : t ∈ Finset.range L) : 0 ≤ cost t := by unfold cost; positivity
  have hs := Finset.sum_nonneg hn
  refine ⟨1 + ∑ t ∈ Finset.range L, cost t, by positivity, ?_⟩
  intro t ht ht'
  rw [le_div_iff₀ (by positivity),
    ← div_le_iff₀ (Real.sqrt_pos.mpr (density_pos ν ht))]
  exact (Finset.single_le_sum hn (Finset.mem_range.mpr ht')).trans
    (le_add_of_nonneg_left zero_le_one)

/-- The integer quotient gives the desired separation and keeps the
intermediate radius positive on all remaining scales. -/
theorem prediction_radius {b t : ℕ} (hb : 2 ≤ b) (ht : 2 * b ≤ t) :
    2 ≤ t / b ∧ b * (t / b) ≤ t ∧ t / b ≤ t ∧ t ≤ 2 * b * (t / b) := by
  have hb' : 0 < b := by omega
  have hr := (Nat.le_div_iff_mul_le hb').mpr ht
  refine ⟨hr, Nat.mul_div_le _ _, Nat.div_le_self _ _, ?_⟩
  have hu := Nat.lt_mul_div_succ t hb'
  have hm := Nat.mul_le_mul_left b (show t / b + 1 ≤ 2 * (t / b) by omega)
  exact hu.le.trans (hm.trans_eq (by ring))

end UniqueCFT.Mirror.Cover
end
