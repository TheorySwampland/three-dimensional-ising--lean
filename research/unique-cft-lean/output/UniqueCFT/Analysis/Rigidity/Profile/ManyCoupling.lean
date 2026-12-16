module

public import UniqueCFT.Analysis.Rigidity.Profile.Coupling
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic.Ring

/-! Transport of a finite family of distinct input slots. The norm
of an iterate is bounded by the product of the corresponding powers
on each individual slot and the inverse power on the output. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι Z : Type*} {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : ∀ i, V i ≃L[ℝ] V i) (F : Z ≃L[ℝ] Z)

def manyCoupling :
    ContinuousMultilinearMap ℝ V Z ≃L[ℝ] ContinuousMultilinearMap ℝ V Z :=
  (ContinuousLinearEquiv.continuousMultilinearMapCongrLeft Z A).trans
    (F.symm.continuousMultilinearMapCongrRight V)

theorem manyCoupling_apply (P : ContinuousMultilinearMap ℝ V Z) (v : ∀ i, V i) :
    manyCoupling A F P v = F.symm (P (fun i => A i (v i))) := rfl

theorem manyCoupling_inv (P : ContinuousMultilinearMap ℝ V Z) (v : ∀ i, V i) :
    (manyCoupling A F).symm P v = F (P (fun i => (A i).symm (v i))) := rfl

theorem manyCoupling_iterate (n : ℕ) (P : ContinuousMultilinearMap ℝ V Z) (v : ∀ i, V i) :
    ((manyCoupling A F).toContinuousLinearMap^n) P v =
      (F.symm.toContinuousLinearMap^n) (P (fun i => ((A i).toContinuousLinearMap^n) (v i))) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change F.symm (((manyCoupling A F).toContinuousLinearMap^n) P (fun i => A i (v i))) = _
    rw [ih,pow_succ' F.symm.toContinuousLinearMap,mul_apply_eq_comp]
    simp only [pow_succ,mul_apply_eq_comp]
    rfl

theorem manyCoupling_iterate_inv (n : ℕ) (P : ContinuousMultilinearMap ℝ V Z) (v : ∀ i, V i) :
    ((manyCoupling A F).symm.toContinuousLinearMap^n) P v =
      (F.toContinuousLinearMap^n) (P (fun i => ((A i).symm.toContinuousLinearMap^n) (v i))) :=
  manyCoupling_iterate (fun i => (A i).symm) F.symm n P v

variable [Fintype ι]

set_option synthInstance.maxSize 4096 in
theorem manyCoupling_power (n : ℕ) :
    magnitude (manyCoupling A F) n ≤
      ‖F.symm.toContinuousLinearMap^n‖ * ∏ i, ‖(A i).toContinuousLinearMap^n‖ := by
  unfold magnitude
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro P
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [manyCoupling_iterate]
  refine ((F.symm.toContinuousLinearMap^n).le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_left (P.le_opNorm_mul_prod_of_le
    (fun i => ((A i).toContinuousLinearMap^n).le_opNorm (v i))) (norm_nonneg _)).trans_eq ?_
  rw [Finset.prod_mul_distrib]
  ring

end UniqueCFT.Rigidity.Profile
end
