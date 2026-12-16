/- Diagnostic probe superseded by Analysis/Rigidity/Profile/Coupling.lean.
The original failing synthesis log is preserved in FullNested.log.

module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-input coefficient transforms by the two input matrices
and the inverse matrix on the output slot. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : V ≃L[ℝ] V) (E : W ≃L[ℝ] W) (F : Z ≃L[ℝ] Z)

abbrev Bilinear (V W Z : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  V →L[ℝ] W →L[ℝ] Z

def coupling : (V →L[ℝ] W →L[ℝ] Z) ≃L[ℝ] (V →L[ℝ] W →L[ℝ] Z) :=
  A.symm.arrowCongr (E.symm.arrowCongr F.symm)

theorem coupling_apply (P : (V →L[ℝ] W →L[ℝ] Z)) (v : V) (w : W) :
    coupling A E F P v w = F.symm (P (A v) (E w)) := rfl

theorem coupling_inv (P : (V →L[ℝ] W →L[ℝ] Z)) (v : V) (w : W) :
    (coupling A E F).symm P v w = F (P (A.symm v) (E.symm w)) := rfl

theorem coupling_iterate (n : ℕ) (P : (V →L[ℝ] W →L[ℝ] Z)) (v : V) (w : W) :
    ((coupling A E F).toContinuousLinearMap^n) P v w =
      (F.symm.toContinuousLinearMap^n) (P ((A.toContinuousLinearMap^n) v)
        ((E.toContinuousLinearMap^n) w)) := by
  induction n generalizing v w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change F.symm (((coupling A E F).toContinuousLinearMap^n) P (A v) (E w)) = _
    rw [ih,pow_succ' F.symm.toContinuousLinearMap,pow_succ A.toContinuousLinearMap,
      pow_succ E.toContinuousLinearMap,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp]
    rfl

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

#synth NormedSpace ℝ (W →L[ℝ] Z)
#synth NormedSpace ℝ (V →L[ℝ] W →L[ℝ] Z)
#synth NormedAddCommGroup (V →L[ℝ] W →L[ℝ] Z)
#synth Norm ((V →L[ℝ] W →L[ℝ] Z) →L[ℝ] V →L[ℝ] W →L[ℝ] Z)
set_option pp.all true in
#check (coupling A E F).toContinuousLinearMap
#check ‖(coupling A E F).toContinuousLinearMap‖
#check ‖(coupling A E F).toContinuousLinearMap^3‖
end UniqueCFT.Rigidity.Profile
end

-/
