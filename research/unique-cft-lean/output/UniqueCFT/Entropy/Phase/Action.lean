module

public import UniqueCFT.Entropy.Phase.Basic

/-!
# Finite modular action and its block weights

The finite action preserves the vector state on its algebra. For a
corner pᵢ A pⱼ the two cyclic pairings differ by a ratio of weights,
expressed here without division.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Spectrum

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} [Fintype ι] (R : Spectrum M ι) (Ω : H)

def action (s : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  R.phase Ω s * A * R.phase Ω (-s)

theorem action_mem (s : ℝ) {A : H →L[ℂ] H} (hA : A ∈ M) :
    R.action Ω s A ∈ M :=
  mul_mem (mul_mem (R.phase_mem Ω s) hA) (R.phase_mem Ω (-s))

theorem action_star (s : ℝ) (A : H →L[ℂ] H) :
    star (R.action Ω s A) = R.action Ω s (star A) := by
  simp only [action, star_mul, phase_star, neg_neg, mul_assoc]

theorem action_mul (s : ℝ) (A B : H →L[ℂ] H) :
    R.action Ω s (A*B) = R.action Ω s A * R.action Ω s B := by
  unfold action
  simp only [mul_assoc]
  rw [← mul_assoc (R.phase Ω (-s)), ← phase_add, neg_add_cancel, phase_zero, one_mul]

theorem action_sub (s : ℝ) (A B : H →L[ℂ] H) :
    R.action Ω s (A-B) = R.action Ω s A - R.action Ω s B := by
  rw [action, mul_sub, sub_mul]
  rfl

theorem action_block (s : ℝ) (i j : ι) {A : H →L[ℂ] H}
    (hl : (R.ray i).p * A = A) (hr : A * (R.ray j).p = A) :
    R.action Ω s A = (wave s (R.weights Ω i) * wave (-s) (R.weights Ω j)) • A := by
  have he : R.phase Ω s * A = wave s (R.weights Ω i) • A := by
    calc
      _ = R.phase Ω s * ((R.ray i).p * A) := by rw [hl]
      _ = _ := by rw [← mul_assoc, phase_right, smul_mul_assoc, hl]
  have hj : A * R.phase Ω (-s) = wave (-s) (R.weights Ω j) • A := by
    calc
      _ = (A * (R.ray j).p) * R.phase Ω (-s) := by rw [hr]
      _ = _ := by rw [mul_assoc, phase_left, mul_smul_comm, hr]
  rw [action, he, smul_mul_assoc, hj, mul_smul]

variable {R Ω} {A B : H →L[ℂ] H}

theorem Diagonal.invariant (h : R.Diagonal Ω) (s : ℝ) (hA : A ∈ M) :
    expect Ω (R.action Ω s A) = expect Ω A := by
  rw [action, mul_assoc, h.phase_cycle s (mul_mem hA (R.phase_mem Ω _)), mul_assoc,
    ← phase_add, neg_add_cancel, phase_zero, mul_one]

theorem Diagonal.norm_action (h : R.Diagonal Ω) (s : ℝ) (hA : A ∈ M) :
    ‖R.action Ω s A Ω‖ = ‖A Ω‖ := by
  have he := h.invariant s (mul_mem (star_mem hA) hA)
  rw [action_mul, ← action_star, expect_star_mul, expect_star_mul,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
  have hh : ‖R.action Ω s A Ω‖^2 = ‖A Ω‖^2 := by exact_mod_cast he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

theorem Diagonal.dist_action (h : R.Diagonal Ω) (s : ℝ) (hA : A ∈ M) (hB : B ∈ M) :
    dist (R.action Ω s A Ω) (R.action Ω s B Ω) = dist (A Ω) (B Ω) := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_apply, ← sub_apply, ← action_sub]
  exact h.norm_action s (sub_mem hA hB)

theorem Diagonal.balance (h : R.Diagonal Ω) {i j : ι} (hA : A ∈ M) (hB : B ∈ M)
    (hl : (R.ray i).p * A = A) (hr : A * (R.ray j).p = A) :
    (R.weights Ω j : ℂ) * expect Ω (A * B) = (R.weights Ω i : ℂ) * expect Ω (B * A) := by
  by_cases hzero : A = 0
  · simp [hzero]
  have he : (R.ray i).coeff (A * B) = (R.ray j).coeff (B * A) := by
    apply smul_left_injective ℂ hzero
    calc
      _ = (R.ray i).coeff (A*B) • ((R.ray i).p * A) := by rw [hl]
      _ = A * ((R.ray j).coeff (B*A) • (R.ray j).p) := by
        rw [← smul_mul_assoc, ← Ray.compress _ (mul_mem hA hB),
          ← Ray.compress _ (mul_mem hB hA)]
        simp only [mul_assoc, hl]
        rw [← mul_assoc A (R.ray j).p, hr, ← mul_assoc (R.ray i).p, hl]
      _ = _ := by rw [mul_smul_comm, hr]
  have hi := h.left i (mul_mem hA hB)
  have hj := h.right j (mul_mem hB hA)
  rw [← mul_assoc, hl] at hi
  rw [mul_assoc, hr] at hj
  rw [hi, hj, he, mul_left_comm]

end UniqueCFT.Entropy.PulseWord.Algebra.Spectrum
end
