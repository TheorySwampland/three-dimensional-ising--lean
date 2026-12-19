module

public import StressTensor.IsingIII.RealTime.Schur.Finite
import Mathlib.Tactic.Positivity

/-! Absolute summability of the form on the full product of energy bands.
This allows either order of summation in the reconstructed matrix element. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Schur

variable {m : ℕ} {K : ℝ} {x y : ℕ → ℝ}

theorem weight_one_le (m i : ℕ) : 1 ≤ weight m i := by
  exact one_le_pow₀ (by simp : (1 : ℝ) ≤ 1 + (i : ℝ))

section

variable {E : Type*} [SeminormedAddCommGroup E] {F : ℕ → ℕ → E}

/-- The output test sequence need only be square summable. The input
pays the graph weight of order `m + 3`. -/
theorem bilinear (hK : 0 ≤ K) (hx : ∀ i, 0 ≤ x i) (hy : ∀ l, 0 ≤ y l)
    (hsx : Summable (fun i => (x i)^2))
    (hsy : Summable (fun l => (weight (m + 3) l * y l)^2))
    (hF : ∀ i l, ‖F i l‖ ≤ K * growth i l / gap i l ^ (m + 5) * x i * y l) :
    Summable (fun p : ℕ × ℕ => weight m p.1 * ‖F p.1 p.2‖) ∧
      (∑' p : ℕ × ℕ, weight m p.1 * ‖F p.1 p.2‖) ≤
        cost * K * Real.sqrt (∑' i, (x i)^2) * Real.sqrt (∑' l, (weight (m + 3) l * y l)^2) := by
  have hb (s : Finset (ℕ × ℕ)) :
      ∑ p ∈ s, weight m p.1 * ‖F p.1 p.2‖ ≤
        cost * K * Real.sqrt (∑' i, (x i)^2) * Real.sqrt (∑' l, (weight (m + 3) l * y l)^2) := by
    have hc := mul_nonneg cost_pos.le hK
    refine (finite s hK hx hy hF).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hsx.sum_le_tsum _ (fun _ _ => sq_nonneg _))) hc)
      (Real.sqrt_le_sqrt (hsy.sum_le_tsum _ (fun _ _ => sq_nonneg _)))
      (Real.sqrt_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))
  have hs := summable_of_sum_le (f := fun p : ℕ × ℕ => weight m p.1 * ‖F p.1 p.2‖)
    (fun _ => mul_nonneg (weight_pos _ _).le (norm_nonneg _)) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

theorem unweight (hs : Summable (fun p : ℕ × ℕ => weight m p.1 * ‖F p.1 p.2‖)) :
    Summable (fun p : ℕ × ℕ => ‖F p.1 p.2‖) ∧
      (∑' p : ℕ × ℕ, ‖F p.1 p.2‖) ≤ ∑' p : ℕ × ℕ, weight m p.1 * ‖F p.1 p.2‖ := by
  have h (p : ℕ × ℕ) : ‖F p.1 p.2‖ ≤ weight m p.1 * ‖F p.1 p.2‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (weight_one_le _ _)
  have ht := hs.of_nonneg_of_le (fun _ => norm_nonneg _) h
  exact ⟨ht, ht.tsum_le_tsum h hs⟩

end

/-- Absolute convergence and Fubini for the original entries, in any
complete normed target. -/
theorem bilinear_sum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : ℕ → ℕ → E}
    (hK : 0 ≤ K) (hx : ∀ i, 0 ≤ x i) (hy : ∀ l, 0 ≤ y l)
    (hsx : Summable (fun i => (x i)^2))
    (hsy : Summable (fun l => (weight (m + 3) l * y l)^2))
    (hF : ∀ i l, ‖F i l‖ ≤ K * growth i l / gap i l ^ (m + 5) * x i * y l) :
    Summable (Function.uncurry F) ∧
      (∑' i, ∑' l, F i l) = (∑' l, ∑' i, F i l) ∧
      ‖∑' i, ∑' l, F i l‖ ≤
        cost * K * Real.sqrt (∑' i, (x i)^2) * Real.sqrt (∑' l, (weight (m + 3) l * y l)^2) := by
  obtain ⟨hs, h⟩ := bilinear hK hx hy hsx hsy hF
  obtain ⟨ht, ht'⟩ := unweight hs
  have hu : Summable (Function.uncurry F) := ht.of_norm
  refine ⟨hu, hu.tsum_comm.symm, ?_⟩
  have he : (∑' i, ∑' l, F i l) = ∑' p, Function.uncurry F p := hu.tsum_prod.symm
  rw [he]
  exact (norm_tsum_le_tsum_norm ht).trans (ht'.trans h)

end StressTensor.IsingIII.RealTime.Schur
end
