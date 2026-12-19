module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

/-! Control extrapolation on a doubled arithmetic grid by going down
the difference table, from order n to order zero. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

variable {X H : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem diff_mem (v : X → H) (M : Submodule ℂ H) (x h : X) (i : ℕ)
    (hM : ∀ j : ℕ, j ≤ i → v (x + j • h) ∈ M) :
    (fwdDiff h)^[i] v x ∈ M := by
  induction i generalizing x with
  | zero => simpa using hM 0 le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine M.sub_mem (ih (x+h) ?_) (ih x (fun j hj => hM j (Nat.le_succ_of_le hj)))
    intro j hj
    rw [add_right_comm, add_assoc, ← succ_nsmul]
    exact hM (j+1) (Nat.succ_le_succ hj)

/-- An approximation in M can be propagated by one grid step at the
cost of adding the errors at two successive orders of difference. -/
theorem extrapolate (v : X → H) (M : Submodule ℂ H) (x h : X) (n : ℕ)
    {b : ℝ} (hb : 0 ≤ b)
    (hM : ∀ j : ℕ, j ≤ n → v (x + j • h) ∈ M)
    (hd : ∀ j : ℕ, j ≤ n → ‖(fwdDiff h)^[n] v (x + j • h)‖ ≤ b) :
    ∃ w ∈ M, ‖v (x + (2 * n) • h) - w‖ ≤ 2 ^ (2 * n) * b := by
  have aux (j i : ℕ) (hi : i ≤ n) (hij : i + j ≤ 2 * n) :
      ∃ w ∈ M, ‖(fwdDiff h)^[i] v (x + j • h) - w‖ ≤ 2 ^ j * b := by
    induction j generalizing i with
    | zero =>
      refine ⟨_, diff_mem v M x h i (fun k hk => hM k (hk.trans hi)), ?_⟩
      simpa using hb
    | succ j ih =>
      rcases hi.eq_or_lt with he | hl
      · subst i
        refine ⟨0,M.zero_mem,?_⟩
        rw [sub_zero]
        exact (hd _ (by omega)).trans
          (le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num)))
      obtain ⟨u,hu,h₁⟩ := ih (i+1) hl (by omega)
      obtain ⟨w,hw,h₂⟩ := ih i hi (by omega)
      refine ⟨u+w,M.add_mem hu hw,?_⟩
      have he : (fwdDiff h)^[i] v (x + j.succ • h) =
          (fwdDiff h)^[i+1] v (x + j • h) + (fwdDiff h)^[i] v (x + j • h) := by
        rw [succ_nsmul, ← add_assoc, Function.iterate_succ_apply', fwdDiff, sub_add_cancel]
      rw [he, add_sub_add_comm]
      exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  exact aux (2 * n) 0 (Nat.zero_le _) (by omega)

end StressTensor.IsingIII.OPE.Buffered.Magnetic
