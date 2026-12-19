module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Action

/-! Split the first Cartesian slot off the finite rotation and its
infinitesimal action, retaining the full tensor on all remaining slots. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial StressTensor.Unitarity

variable {n : ℕ} {E : Type*}

theorem rotate_cons [AddCommMonoid E] [Module ℝ E] (i j : Fin 3) (t : ℝ)
    (T : Index (n+1) → E) (a : Fin 3) (v : Index n) :
    rotate i j t T (Fin.cons a v) = ∑ b : Fin 3, planeTurn i j t (axis a) b •
      rotate i j t (fun w => T (Fin.cons b w)) v := by
  unfold rotate
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_smul, Finset.smul_sum]

theorem action_cons [NormedAddCommGroup E]
    (i j : Fin 3) (T : Index (n+1) → E) (a : Fin 3) (v : Index n) :
    action i j T (Fin.cons a v) = slot i j a (fun b => T (Fin.cons b v)) +
      action i j (fun w => T (Fin.cons a w)) v := by
  unfold action
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, Fin.cons_update]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
