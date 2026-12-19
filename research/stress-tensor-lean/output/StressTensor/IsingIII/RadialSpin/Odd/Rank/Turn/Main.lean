module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Turn.Cons
import StressTensor.Primary.Frame.Derivative

/-! Differentiate the Cartesian action one slot at a time. Passing from
the reflection parameter to the physical angle removes the factor two. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial StressTensor.Unitarity
open StressTensor.Primary.Frame (sum_deriv)

variable {n : ℕ} {E : Type*}

theorem rotate_empty [AddCommMonoid E] [Module ℝ E] (i j : Fin 3) (t : ℝ)
    (T : Index 0 → E) (v : Index 0) : rotate i j t T v = T v := by
  unfold rotate
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _), Fin.prod_univ_zero, one_smul]
  exact fun w _ h => (h (Subsingleton.elim w v)).elim

theorem rotate_zero [AddCommMonoid E] [Module ℝ E] (i j : Fin 3)
    (T : Index n → E) (v : Index n) : rotate i j 0 T v = T v := by
  have he (a : Fin 3) : planeTurn i j 0 (axis a) = axis a := by simp [planeTurn, planeNormal]
  unfold rotate
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · simp only [he, axis_self, Finset.prod_const_one, one_smul]
  intro w _ h
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  rw [Finset.prod_eq_zero (f := fun l => planeTurn i j 0 (axis (v l)) (w l))
    (Finset.mem_univ k) (by rw [he, axis_other hk.symm]), zero_smul]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {i j : Fin 3}

private theorem sum_axis (i j a : Fin 3) (V : Fin 3 → E) :
    (∑ b, planeTurn i j 0 (axis a) b • V b) = V a := by
  have he : planeTurn i j 0 (axis a) = axis a := by simp [planeTurn, planeNormal]
  rw [he]
  simp [axis, Pi.single_apply, ite_smul]

private theorem rotate_double_deriv (hij : i < j) (T : Index n → E) (v : Index n) :
    HasDerivAt (fun t => rotate i j t T v) ((2 : ℝ) • action i j T v) 0 := by
  induction n with
  | zero =>
    simpa only [rotate_empty, action, Fin.sum_univ_zero, smul_zero] using
      hasDerivAt_const (0 : ℝ) (T v)
  | succ n ih =>
    obtain ⟨⟨a, w⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).surjective v
    rw [Fin.consEquiv_apply]
    let V (t : ℝ) (b : Fin 3) := rotate i j t (fun x => T (Fin.cons b x)) w
    let G (b : Fin 3) := (2 : ℝ) • action i j T (Fin.cons b w)
    have hv : V 0 = fun b => T (Fin.cons b w) := funext fun _ => rotate_zero _ _ _ _
    have h := sum_deriv hij (axis a) V G 0 (fun b => by
      dsimp only [G]
      rw [hv, action_cons, smul_add, neg_smul, neg_add_cancel_left]
      exact ih (fun x => T (Fin.cons b x)) w)
    rw [sum_axis] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rotate_cons _ _ _ T a w)

/-- The derivative in physical angular units acts once on each slot. -/
theorem rotate_deriv (hij : i < j) (T : Index n → E) (v : Index n) :
    HasDerivAt (fun t => rotate i j (t/2) T v) (action i j T v) 0 := by
  have h := (rotate_double_deriv hij T v).scomp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).div_const 2) (zero_div (2 : ℝ)).symm
  simpa only [Function.comp_def, smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    one_smul] using h

end StressTensor.IsingIII.RadialSpin.Odd.Rank
