module

public import UniqueCFT.Analysis.Rigidity.Profile.ManyCoupling
import Mathlib.Tactic.Positivity

/-! The outside coefficient of a collision leaves a single insertion
free. All other arguments, as well as both arguments of the short
coefficient, are evaluated by continuous linear maps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

variable {ι Z : Type*} {V : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def atTuple (v : ∀ i, V i) : ContinuousMultilinearMap ℝ V Z →L[ℝ] Z :=
  LinearMap.mkContinuous
    (show ContinuousMultilinearMap ℝ V Z →ₗ[ℝ] Z from
      { toFun := fun P => P v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
    (∏ i, ‖v i‖) fun P => (P.le_opNorm v).trans_eq (mul_comm _ _)

theorem atTuple_apply (v : ∀ i, V i) (P : ContinuousMultilinearMap ℝ V Z) :
    atTuple v P = P v := rfl

variable [DecidableEq ι]

def atSlot (v : ∀ i, V i) (i : ι) :
    ContinuousMultilinearMap ℝ V Z →L[ℝ] (V i →L[ℝ] Z) :=
  LinearMap.mkContinuous
    (show ContinuousMultilinearMap ℝ V Z →ₗ[ℝ] (V i →L[ℝ] Z) from
      { toFun := fun P => P.toContinuousLinearMap v i
        map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl })
    (∏ j ∈ Finset.univ.erase i, ‖v j‖) (by
      intro P
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro u
      change ‖P (Function.update v i u)‖ ≤ _
      refine (P.le_opNorm _).trans_eq ?_
      rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self,
        ←mul_assoc,mul_comm _ ‖P‖]
      congr 2
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

theorem atSlot_apply (v : ∀ i, V i) (i : ι)
    (P : ContinuousMultilinearMap ℝ V Z) (u : V i) :
    atSlot v i P u = P (Function.update v i u) := rfl

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option synthInstance.maxSize 4096 in
def atPair (x : X) (y : Y) : (X →L[ℝ] Y →L[ℝ] Z) →L[ℝ] Z :=
  (ContinuousLinearMap.apply ℝ Z y).comp (ContinuousLinearMap.apply ℝ (Y →L[ℝ] Z) x)

theorem atPair_apply (x : X) (y : Y) (P : X →L[ℝ] Y →L[ℝ] Z) :
    atPair x y P = P x y := rfl

end UniqueCFT.Rigidity.Profile.Short
end
