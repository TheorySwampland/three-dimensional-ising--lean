module

public import UniqueCFT.Analysis.Rigidity.Profile.Coupling
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Module

/-! A pair of generalized eigenoperators acts by precomposition and
postcomposition with product eigenvalue. Applying this twice gives
the order needed for two incoming marks and one outgoing channel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open ContinuousLinearMap

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def sandwich (L : W →L[ℝ] W) (R : V →L[ℝ] V) :
    (V →L[ℝ] W) →L[ℝ] (V →L[ℝ] W) :=
  (compL ℝ V W W L).comp ((compL ℝ V V W).flip R)

theorem sandwich_apply (L : W →L[ℝ] W) (R : V →L[ℝ] V) (T : V →L[ℝ] W) (x : V) :
    sandwich L R T x = L (T (R x)) := rfl

theorem sandwich_power (L : W →L[ℝ] W) (R : V →L[ℝ] V) (n : ℕ) (T : V →L[ℝ] W) (x : V) :
    (sandwich L R ^ n) T x = (L^n) (T ((R^n) x)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,sandwich_apply,ih,pow_succ' L,pow_succ R,
      mul_apply_eq_comp,mul_apply_eq_comp]

theorem sandwich_sub_pow {L : W →L[ℝ] W} {R : V →L[ℝ] V} {a b : ℝ} {m n : ℕ}
    (hL : (L-a • 1)^m = 0) (hR : (R-b • 1)^n = 0) :
    (sandwich L R - (a*b) • 1)^(m+n) = 0 := by
  have he : sandwich L R - (a*b) • 1 =
      sandwich (L-a • 1) R + sandwich (a • 1) (R-b • 1) := by
    ext T x
    simp only [sub_apply,smul_apply,one_apply_eq_self,add_apply,sandwich_apply,map_sub,map_smul]
    module
  have hc : Commute (sandwich (L-a • 1) R) (sandwich (a • 1) (R-b • 1)) := by
    unfold Commute SemiconjBy
    ext T x
    simp only [mul_apply_eq_comp,sandwich_apply,sub_apply,smul_apply,one_apply_eq_self,
      map_smul,map_sub]
    module
  rw [he]
  apply hc.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (m := m) (n := n) _ _ (Nat.le_succ _)
  · ext T x
    rw [sandwich_power,hL]
    rfl
  ext T x
  rw [sandwich_power,hR,zero_apply,map_zero,map_zero]
  rfl

theorem coupling_sub_pow {A : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {F : Z ≃L[ℝ] Z}
    {a e f : ℝ} {m n k : ℕ} (hA : (A.symm.toContinuousLinearMap-a • 1)^m = 0)
    (hE : (E.symm.toContinuousLinearMap-e • 1)^n = 0)
    (hF : (F.toContinuousLinearMap-f • 1)^k = 0) :
    ((Profile.coupling A E F).symm.toContinuousLinearMap - (f*e*a) • 1)^(k+n+m) = 0 :=
  sandwich_sub_pow (sandwich_sub_pow hF hE) hA

end UniqueCFT.Rigidity.Ward
end
