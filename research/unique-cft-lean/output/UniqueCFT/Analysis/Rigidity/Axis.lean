module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! A coordinate used to eliminate one nonzero derivative. Choose
the same scalar functional on source and target, nonzero on a vector
and on its image. No spectral condition is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E →L[ℝ] E}

structure Axis (L : E →L[ℝ] E) where
  read : E →L[ℝ] ℝ
  vector : E
  unit : read vector = 1
  active : read (L vector) ≠ 0

namespace Axis

theorem exists_axis (h : L ≠ 0) : Nonempty (Axis L) := by
  obtain ⟨x,hx⟩ : ∃ x, L x ≠ 0 := by
    by_contra! hz
    exact h (ContinuousLinearMap.ext hz)
  obtain ⟨R,_,hR⟩ := exists_dual_vector'' ℝ (L x)
  change R (L x) = ‖L x‖ at hR
  have hr := hR.trans_ne (norm_ne_zero_iff.mpr hx)
  obtain ⟨v,hv,ht⟩ : ∃ v, R v ≠ 0 ∧ R (L v) ≠ 0 := by
    by_cases hx' : R x = 0
    · by_cases he : R (L (L x)) = 0
      · exact ⟨x+L x,by rw [map_add,hx',zero_add]; exact hr,
          by rw [map_add,map_add,he,add_zero]; exact hr⟩
      exact ⟨L x,hr,he⟩
    exact ⟨x,hx',hr⟩
  refine ⟨⟨R,(R v)⁻¹ • v,?_,?_⟩⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  · rw [map_smul,map_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hv) ht

variable (a : Axis L)

abbrev Slice := a.read.ker

def linear : E ≃ₗ[ℝ] a.Slice × ℝ where
  toFun x := (⟨x-a.read x • a.vector,by
    change a.read (x-a.read x • a.vector) = 0
    rw [map_sub,map_smul,a.unit,smul_eq_mul,mul_one,sub_self]⟩,a.read x)
  invFun y := (y.1:E) + y.2 • a.vector
  left_inv x := sub_add_cancel _ _
  right_inv := by
    rintro ⟨⟨x,hx⟩,t⟩
    change a.read x = 0 at hx
    have he : a.read (x+t • a.vector) = t := by
      rw [map_add,hx,map_smul,a.unit,smul_eq_mul,mul_one,zero_add]
    exact Prod.ext (Subtype.ext (show x+t • a.vector - a.read (x+t • a.vector) • a.vector = x by
      rw [he,add_sub_cancel_right])) he
  map_add' := by
    intro x y
    refine Prod.ext (Subtype.ext ?_) (map_add a.read _ _)
    change x+y-a.read (x+y) • a.vector = x-a.read x • a.vector + (y-a.read y • a.vector)
    rw [map_add,add_smul]
    abel
  map_smul' := by
    intro t x
    refine Prod.ext (Subtype.ext ?_) (map_smul a.read _ _)
    change t • x-a.read (t • x) • a.vector = t • (x-a.read x • a.vector)
    rw [map_smul,smul_sub,smul_smul,smul_eq_mul]

variable [FiniteDimensional ℝ E]

def split : E ≃L[ℝ] a.Slice × ℝ := a.linear.toContinuousLinearEquiv

theorem split_snd (x : E) : (a.split x).2 = a.read x := rfl

theorem dimension : Module.finrank ℝ a.Slice + 1 = Module.finrank ℝ E := by
  rw [← a.linear.finrank_eq.symm,Module.finrank_prod,Module.finrank_self]

def drop : E →L[ℝ] a.Slice :=
  (ContinuousLinearMap.fst ℝ a.Slice ℝ).comp (a.split : E →L[ℝ] a.Slice × ℝ)

def derivative : E →L[ℝ] a.Slice × ℝ := a.drop.prod (a.read.comp L)

theorem injective : Function.Injective a.derivative := by
  have he (z : E) (hz : a.derivative z = 0) : z = 0 := by
    have h₁ := congrArg (fun p : a.Slice × ℝ => (p.1:E)) hz
    have h₂ : a.read (L z) = 0 := congrArg Prod.snd hz
    change z-a.read z • a.vector = 0 at h₁
    have he := sub_eq_zero.mp h₁
    rw [he,map_smul,map_smul,smul_eq_mul] at h₂
    have hp := (mul_eq_zero.mp h₂).resolve_right a.active
    rw [he,hp,zero_smul]
  intro x y hxy
  exact sub_eq_zero.mp (he _ (by rw [map_sub,hxy,sub_self]))

def equivalence : E ≃L[ℝ] a.Slice × ℝ :=
  (a.derivative.toLinearMap.linearEquivOfInjective a.injective
    a.linear.finrank_eq).toContinuousLinearEquiv

theorem equivalence_eq : (a.equivalence : E →L[ℝ] a.Slice × ℝ) = a.derivative := rfl

end Axis
end UniqueCFT.Rigidity
end
