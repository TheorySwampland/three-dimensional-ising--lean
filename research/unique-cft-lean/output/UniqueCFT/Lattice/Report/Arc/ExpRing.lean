module

public import UniqueCFT.Lattice.Report.Arc.Exponential
public import UniqueCFT.Lattice.Report.Arc.Posterior
import Mathlib.RingTheory.Nilpotent.Exp

/-! The real exponential on a finite local coefficient algebra.
The residue detects the scalar component. The positive-degree part
of exp(x)-1 has invertible linear factor after division by x. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null
open scoped Classical

variable {A : Type} [CommRing A] [Algebra ℝ A] (b : Base A)

def expRing (x : A) : A :=
  Real.exp (b.residue x) • finiteExp b.order (x - algebraMap ℝ A (b.residue x))

private theorem pure_residue (x : A) :
    b.residue (x - algebraMap ℝ A (b.residue x)) = 0 := by
  rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]

theorem residue_expRing (x : A) : b.residue (expRing b x) = Real.exp (b.residue x) := by
  rw [expRing,map_smul,finiteExp,map_sum,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Resampling.positive_order b))]
  · simp
  intro k _ hk
  rw [map_smul,map_pow,pure_residue,zero_pow hk,smul_zero]

theorem expRing_add (x y : A) : expRing b (x+y) = expRing b x * expRing b y := by
  let : Module ℚ A := Module.compHom A (algebraMap ℚ ℝ)
  let p (z : A) := z - algebraMap ℝ A (b.residue z)
  have hm (z) : (p z)^b.order = 0 := Resampling.zero_power b (pure_residue b z)
  have he (z) : finiteExp b.order (p z) = IsNilpotent.exp (p z) := by
    rw [IsNilpotent.exp_eq_sum (hm z)]
    refine Finset.sum_congr rfl fun r _ => ?_
    change _ = (algebraMap ℚ ℝ (r.factorial : ℚ)⁻¹) • (p z)^r
    rw [map_inv₀,map_natCast]
  have ha : p (x+y) = p x + p y := by simp only [p,map_add,sub_add_sub_comm]
  change Real.exp (b.residue (x+y)) • finiteExp b.order (p (x+y)) =
    (Real.exp (b.residue x) • finiteExp b.order (p x)) *
      (Real.exp (b.residue y) • finiteExp b.order (p y))
  rw [map_add,Real.exp_add,he,ha,IsNilpotent.exp_add_of_commute (Commute.all _ _)
    (show IsNilpotent (p x) from ⟨_,hm x⟩) (show IsNilpotent (p y) from ⟨_,hm y⟩),
    he,he,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem expRing_zero : expRing b 0 = 1 := by
  rw [expRing,map_zero,map_zero,sub_zero,Real.exp_zero,one_smul,finiteExp,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Resampling.positive_order b))]
  · simp
  intro k _ hk
  rw [zero_pow hk,smul_zero]

private theorem kernel_expRing {x : A} (h : expRing b x = 1) : x = 0 := by
  have hx : b.residue x = 0 := by
    have hh := congrArg b.residue h
    rwa [residue_expRing,map_one,Real.exp_eq_one_iff] at hh
  rw [expRing,hx,Real.exp_zero,one_smul,map_zero,sub_zero,
    finiteExp_stable (Resampling.zero_power b hx) (Nat.le_succ _)] at h
  let g := ∑ i ∈ Finset.range b.order, (((i+1).factorial:ℝ)⁻¹) • x^i
  have hg : b.residue g = 1 := by
    unfold g
    rw [map_sum,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Resampling.positive_order b))]
    · simp
    intro k _ hk
    rw [map_smul,map_pow,hx,zero_pow hk,smul_zero]
  have hi : IsUnit g := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans
    (Posterior.inverse_mul b (show 0 < b.residue g by rw [hg]; exact zero_lt_one)))
  have he : finiteExp (b.order+1) x = x * g + 1 := by
    simp only [finiteExp,Finset.sum_range_succ',g,Finset.mul_sum,mul_smul_comm,←pow_succ',
      Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul]
  rw [he,add_eq_right] at h
  exact hi.mul_left_inj.mp (h.trans (zero_mul g).symm)

theorem expRing_injective : Function.Injective (expRing b) := by
  intro x y h
  apply sub_eq_zero.mp
  apply kernel_expRing b
  rw [sub_eq_add_neg,expRing_add,h,←expRing_add,add_neg_cancel,expRing_zero]

end UniqueCFT.Report.Arc
end
