module

public import IsingI.WireBound.Join
import IsingI.Barrier.GKS

/-! Correlations on finite-strength wire graphs. The covariance bound
controls a single wire, and the two-field influence comparison controls
each terminal of a pair of wires. -/

@[expose] public section
noncomputable section
namespace IsingI.WireBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS

variable {V : Type*} [Fintype V] {J : V → V → ℝ} {h k : V → ℝ}

theorem one_left (J : V → V → ℝ) (h : V → ℝ) (i : V) :
    correlation (join J h 0) 0 (.inr false) (.inl i) = mean J h i := by
  rw [left_join, add_zero, sub_zero, ← mul_add]
  exact mul_div_cancel_right₀ _ (add_pos (part_pos J h) (part_pos J h)).ne'

theorem one_ordinary (J : V → V → ℝ) (h : V → ℝ) (i j : V) :
    correlation (join J h 0) 0 (.inl i) (.inl j) = correlation J h i j := by
  rw [ordinary_join, add_zero, sub_zero, ← mul_add]
  exact mul_div_cancel_right₀ _ (add_pos (part_pos J h) (part_pos J h)).ne'

/-- Restoring either auxiliary spin and its incident edges only raises
the original zero-field correlation between two ordinary sites. -/
theorem ordinary_le_join (hJ : ∀ i j, 0 ≤ J i j) (hh : 0 ≤ h) (hk : 0 ≤ k) (i j : V) :
    correlation J 0 i j ≤ correlation (join J h k) 0 (.inl i) (.inl j) := by
  rw [← one_ordinary J 0 i j]
  refine Barrier.correlation_mono_coupling (join_nonneg hJ le_rfl le_rfl) ?_ _ _
  rintro (x | a) (y | (_ | _))
  · exact le_rfl
  · exact hh x
  · exact hk x
  all_goals exact le_rfl

/-- The truncated correlation with one box pinned is bounded by the
ordinary zero-field correlation. -/
theorem one_upper (hJ : ∀ i j, 0 ≤ J i j) (h : V → ℝ) (i j : V) :
    correlation (join J h 0) 0 (.inl i) (.inl j) ≤
      correlation J 0 i j + mean J h i * mean J h j := by
  rw [one_ordinary]
  exact sub_le_iff_le_add.mp (covariance_le_zero_field J hJ h i j)

theorem pair_range (hJ : ∀ i j, 0 ≤ J i j) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    0 ≤ correlation (join J h k) 0 (.inr false) (.inr true) ∧
      correlation (join J h k) 0 (.inr false) (.inr true) ≤ 1 := by
  refine ⟨Barrier.correlation_nonneg (join_nonneg hJ hh hk) _ _, ?_⟩
  rw [pair_join, div_le_one (add_pos (part_pos J _) (part_pos J _))]
  exact (sub_le_self _ (part_pos J _).le).trans (le_add_of_nonneg_right (part_pos J _).le)

private theorem signs_arithmetic {a b m n P N g : ℝ}
    (hP : 0 < P) (hN : 0 < N) (hg : 0 ≤ g) (he : g = (P - N) / (P + N))
    (hm : a + b ≤ 2 * m) (hn : a - b ≤ 2 * n) :
    (a * P + b * N) / (P + N) ≤ m + g * n ∧
      (a * P - b * N) / (P + N) ≤ n + g * m := by
  have ht := add_pos hP hN
  have ha : (a * P + b * N) / (P + N) = (a + b) / 2 + g * ((a - b) / 2) := by
    rw [he]
    field_simp
    ring
  have hb : (a * P - b * N) / (P + N) = (a - b) / 2 + g * ((a + b) / 2) := by
    rw [he]
    field_simp
    ring
  rw [ha, hb]
  have ha' : (a + b) / 2 ≤ m := by linarith only [hm]
  have hb' : (a - b) / 2 ≤ n := by linarith only [hn]
  exact ⟨add_le_add ha' (mul_le_mul_of_nonneg_left hb' hg),
    add_le_add hb' (mul_le_mul_of_nonneg_left ha' hg)⟩

/-- Average the two conditional magnetizations with their exact weights.
DSS bounds their half-sum and half-difference by the separate one-box
magnetizations on the original domain. -/
theorem two_upper (hJ : ∀ i j, 0 ≤ J i j) (hh : 0 ≤ h) (hk : 0 ≤ k) (i : V) :
    correlation (join J h k) 0 (.inr false) (.inl i) ≤
      mean J h i + correlation (join J h k) 0 (.inr false) (.inr true) * mean J k i ∧
    correlation (join J h k) 0 (.inr true) (.inl i) ≤
      mean J k i + correlation (join J h k) 0 (.inr false) (.inr true) * mean J h i := by
  have h₁ := influence J hJ k h hh i
  rw [add_comm k h, ← neg_sub h k, mean_neg, mean_neg] at h₁
  have h₂ := influence J hJ h k hk i
  rw [mean_neg] at h₂
  rw [left_join, right_join]
  exact signs_arithmetic (part_pos _ _) (part_pos _ _) (pair_range hJ hh hk).1
    (pair_join J h k) (by linarith only [h₁]) (by linarith only [h₂])

theorem wire_range {t : ℝ} (ht : 0 ≤ t) (T : Finset Site) (o p : Site) (r : ℕ) :
    0 ≤ wire t T o p r ∧ wire t T o p r ≤ 1 := by
  rw [wire_eq]
  exact pair_range (Harnack.coupling_nonneg _) (boxField_nonneg ht _ _ _) (boxField_nonneg ht _ _ _)

end IsingI.WireBound
end
