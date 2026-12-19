module

public import StressTensor.IsingIII.RealTime.Schur.Bilinear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing vector-valued blocks with a loss of three energy powers.
Every row converges absolutely. Its sum of norms satisfies the same
square estimate as the norm of the vector sum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Schur

variable {E : Type*} [SeminormedAddCommGroup E]
    {m : ℕ} {K : ℝ} {y : ℕ → ℝ} {F : ℕ → ℕ → E}

private theorem cancel_root {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u ≤ c * Real.sqrt u * Real.sqrt v) :
    u ≤ c^2 * v := by
  rcases hu.eq_or_lt with h₀ | h₀
  · exact h₀.symm.trans_le (mul_nonneg (sq_nonneg _) hv)
  have he : Real.sqrt u ≤ c * Real.sqrt v := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 h₀)
    rw [← sq, Real.sq_sqrt hu, ← mul_assoc, mul_comm _ c]
    exact h
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rwa [Real.sq_sqrt hu, mul_pow, Real.sq_sqrt hv] at hh

/-- Finite sections, even for vectors with no assumed relation across rows. -/
theorem output_finite (s t : Finset ℕ) (hK : 0 ≤ K) (hy : ∀ l ∈ t, 0 ≤ y l)
    (hF : ∀ i ∈ s, ∀ l ∈ t, ‖F i l‖ ≤ K * growth i l / gap i l ^ (m + 5) * y l) :
    ∑ i ∈ s, (weight m i * ∑ l ∈ t, ‖F i l‖)^2 ≤
      (cost * K)^2 * ∑ l ∈ t, (weight (m + 3) l * y l)^2 := by
  let x (i : ℕ) := weight m i * ∑ l ∈ t, ‖F i l‖
  have hx (i : ℕ) : 0 ≤ x i :=
    mul_nonneg (weight_pos _ _).le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  let g (i l : ℕ) := x i * ‖F i l‖
  have hg (i l : ℕ) : ‖g i l‖ = x i * ‖F i l‖ :=
    Real.norm_of_nonneg (mul_nonneg (hx i) (norm_nonneg _))
  have he (i : ℕ) : ∑ l ∈ t, weight m i * ‖g i l‖ = (x i)^2 := by
    simp only [hg, ← Finset.mul_sum]
    unfold x
    ring
  have hb := rectangular (m := m) (F := g) s t hK (fun i _ => hx i) hy (by
    intro i hi l hl
    rw [hg, mul_assoc _ (x i), mul_left_comm _ (x i)]
    exact mul_le_mul_of_nonneg_left (hF i hi l hl) (hx i))
  simp_rw [he] at hb
  exact cancel_root (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hb

theorem row_summable (hK : 0 ≤ K) (hy : ∀ l, 0 ≤ y l)
    (hsy : Summable (fun l => (weight (m + 3) l * y l)^2))
    (hF : ∀ i l, ‖F i l‖ ≤ K * growth i l / gap i l ^ (m + 5) * y l) (i : ℕ) :
    Summable (fun l => ‖F i l‖) := by
  refine summable_of_sum_le (c := cost * K * Real.sqrt (∑' l, (weight (m + 3) l * y l)^2))
    (fun _ => norm_nonneg _) (fun t => ?_)
  have hb := rectangular (m := m) (F := F) (x := fun _ => 1) {i} t hK
    (fun _ _ => zero_le_one) (fun l _ => hy l) (by
      intro j _ l _
      rw [mul_one]
      exact hF j l)
  simp only [Finset.sum_singleton, one_pow, Real.sqrt_one, mul_one, ← Finset.mul_sum] at hb
  refine (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (weight_one_le m i)).trans (hb.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hsy.sum_le_tsum _ (fun _ _ => sq_nonneg _))) (mul_nonneg cost_pos.le hK)

/-- The estimate on the full square sum of absolute row sums. -/
theorem output_absolute (hK : 0 ≤ K) (hy : ∀ l, 0 ≤ y l)
    (hsy : Summable (fun l => (weight (m + 3) l * y l)^2))
    (hF : ∀ i l, ‖F i l‖ ≤ K * growth i l / gap i l ^ (m + 5) * y l) :
    Summable (fun i => (weight m i * ∑' l, ‖F i l‖)^2) ∧
      (∑' i, (weight m i * ∑' l, ‖F i l‖)^2) ≤
        (cost * K)^2 * ∑' l, (weight (m + 3) l * y l)^2 := by
  have hb (s : Finset ℕ) :
      ∑ i ∈ s, (weight m i * ∑' l, ‖F i l‖)^2 ≤
        (cost * K)^2 * ∑' l, (weight (m + 3) l * y l)^2 := by
    apply le_of_tendsto' (tendsto_finsetSum s fun i _ =>
      (((row_summable hK hy hsy hF i).hasSum.tendsto_sum_nat).const_mul (weight m i)).pow 2)
    intro n
    refine (output_finite s (Finset.range n) hK (fun l _ => hy l)
      (fun i _ l _ => hF i l)).trans ?_
    exact mul_le_mul_of_nonneg_left (hsy.sum_le_tsum _ (fun _ _ => sq_nonneg _)) (sq_nonneg _)
  have hs := summable_of_sum_le (f := fun i => (weight m i * ∑' l, ‖F i l‖)^2)
    (fun _ => sq_nonneg _) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-- Vector-valued Schur bound for all input bands at once. -/
theorem output [CompleteSpace E] (hK : 0 ≤ K) (hy : ∀ l, 0 ≤ y l)
    (hsy : Summable (fun l => (weight (m + 3) l * y l)^2))
    (hF : ∀ i l, ‖F i l‖ ≤ K * growth i l / gap i l ^ (m + 5) * y l) :
    (∀ i, Summable (F i)) ∧
      Summable (fun i => (weight m i * ‖∑' l, F i l‖)^2) ∧
      (∑' i, (weight m i * ‖∑' l, F i l‖)^2) ≤
        (cost * K)^2 * ∑' l, (weight (m + 3) l * y l)^2 := by
  have hr := row_summable hK hy hsy hF
  obtain ⟨hs, hb⟩ := output_absolute hK hy hsy hF
  have hh (i : ℕ) : (weight m i * ‖∑' l, F i l‖)^2 ≤ (weight m i * ∑' l, ‖F i l‖)^2 :=
    pow_le_pow_left₀ (mul_nonneg (weight_pos _ _).le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hr i)) (weight_pos _ _).le) _
  have ht := hs.of_nonneg_of_le (fun _ => sq_nonneg _) hh
  exact ⟨fun i => (hr i).of_norm, ht, (ht.tsum_le_tsum hh hs).trans hb⟩

end StressTensor.IsingIII.RealTime.Schur
end
