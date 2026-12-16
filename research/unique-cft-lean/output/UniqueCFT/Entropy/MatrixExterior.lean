module

public import UniqueCFT.Entropy.MatrixPinchTrial
public import UniqueCFT.Entropy.Kosaki.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior actions on the two-copy fibers

An exterior operator can mix spectator indices while using the classical
record as a parameter. It commutes with every interior matrix that keeps
the record fixed. No restrictions on matrix entries between different
spectator fibers are needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.Fiber

open Matrix WithLp Mutual
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {W U L : Type*} [Fintype W] [Fintype U]

/-- Apply one spectator matrix for each value of the observed label. -/
def exterior (label : U → L) (Y : L → Matrix W W ℝ) :
    FiberSpace W U →L[ℝ] FiberSpace W U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => vector fun w i => ∑ w', Y (label i) w w' * v w' i
      map_add' := by
        intro u v
        apply PiLp.ext
        intro w
        apply PiLp.ext
        intro i
        simp [vector, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro w
        apply PiLp.ext
        intro i
        simp [vector, Finset.mul_sum, mul_left_comm] }

theorem exterior_apply (label : U → L) (Y : L → Matrix W W ℝ) (v : FiberSpace W U)
    (w : W) (i : U) :
    exterior label Y v w i = ∑ w', Y (label i) w w' * v w' i := rfl

theorem exterior_commute [DecidableEq U] (label : U → L) (Y : L → Matrix W W ℝ)
    {X : Matrix U U ℝ} (hX : ∀ i j, X i j ≠ 0 → label i = label j) :
    Commute (exterior label Y) (act W X) := by
  change (exterior label Y).comp (act W X) = (act W X).comp (exterior label Y)
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro w
  apply PiLp.ext
  intro i
  change ∑ w', Y (label i) w w' * ∑ j, X i j * v w' j =
    ∑ j, X i j * ∑ w', Y (label j) w w' * v w' j
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w' _ => ?_
  by_cases h : X i j = 0
  · simp [h]
  rw [hX i j h, mul_left_comm]

theorem exterior_commute_readOn [DecidableEq U] [DecidableEq L] {A : Type*}
    (e : U ≃ A × L) (Y : L → Matrix W W ℝ) {X : Matrix U U ℝ} (hx : readOn e X = X) :
    Commute (exterior (fun i => (e i).2) Y) (act W X) := by
  apply exterior_commute
  intro i j hij
  by_contra h
  exact hij ((Matrix.ext_iff.mpr hx i j).symm.trans ((readOn_apply e X i j).trans
    (ite_eq_right h)))

theorem exterior_norm_le [DecidableEq W] (label : U → L) (Y : L → Matrix W W ℝ)
    {K : ℝ} (hk : 0 ≤ K) (hY : ∀ l, ‖Y l‖ ≤ K) :
    ‖exterior label Y‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, mul_pow,
    PiLp.norm_sq_eq_of_L2]
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun w i => (v w i) ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (sq_mulVec_le (Y (label i)) (fun w => v w i)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hY _) _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem exterior_adjoint (label : U → L) (Y : L → Matrix W W ℝ) :
    ContinuousLinearMap.adjoint (exterior label Y) = exterior label (fun l => (Y l)ᵀ) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  simp only [PiLp.inner_apply, Real.inner_apply, exterior_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := W))
    (t := Finset.univ (α := U))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end UniqueCFT.Entropy.Kosaki.Fiber
end
