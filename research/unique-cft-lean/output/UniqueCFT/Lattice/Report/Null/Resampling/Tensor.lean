module

public import UniqueCFT.Lattice.Report.Null.Resampling.Scalar
public import UniqueCFT.Lattice.Report.Null.Resampling.Control
public import UniqueCFT.Lattice.Report.Null.Evaluation
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! A region kernel valued in the finite coefficient algebra acts on
the full scalar extension of rapidly localized observations. Its
pointwise evaluation is the exact sum over all changed words. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Instrument TensorProduct
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] {T : Family Y A}

def RegularFamily (T : Family Y A) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, RegularRow (fun k x z => l (T k x z))

namespace RegularFamily

variable [FiniteDimensional ℝ A] (h : RegularFamily T)

def component (h : RegularFamily T) (k : ℕ) (f : ↥(localized Y)) : A ⊗[ℝ] ↥(localized Y) :=
  let b := Module.finBasis ℝ A
  ∑ i, b i ⊗ₜ[ℝ] (h (b.coord i)).scalar k f

theorem component_eval (k : ℕ) (f : ↥(localized Y)) (x : Site → Y) :
    eval x (h.component k f) =
      ∑ z, f.val (overwrite (box k) x z) • T k x z := by
  let b := Module.finBasis ℝ A
  change eval x (∑ i, b i ⊗ₜ[ℝ] (h (b.coord i)).scalar k f) = _
  rw [map_sum]
  simp only [eval_tmul,RegularRow.scalar_apply,action,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  conv_rhs => rw [←b.sum_repr (T k x z)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm,mul_smul]
  rfl

def linear (h : RegularFamily T) (k : ℕ) :
    ↥(localized Y) →ₗ[ℝ] A ⊗[ℝ] ↥(localized Y) where
  toFun := h.component k
  map_add' f g := by
    apply eval_ext
    intro x
    simp only [map_add,component_eval,Submodule.coe_add,Pi.add_apply,add_smul,
      Finset.sum_add_distrib]
  map_smul' c f := by
    apply eval_ext
    intro x
    rw [RingHom.id_apply,component_eval,LinearMap.map_smul_of_tower,component_eval]
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      Finset.smul_sum,mul_smul]

def operator (h : RegularFamily T) (k : ℕ) : Module.End A (A ⊗[ℝ] ↥(localized Y)) :=
  (h.linear k).liftBaseChange A

theorem eval_operator (k : ℕ) (f : A ⊗[ℝ] ↥(localized Y)) (x : Site → Y) :
    eval x (h.operator k f) =
      ∑ z, T k x z * eval (overwrite (box k) x z) f := by
  induction f using TensorProduct.inductionOn with
  | tmul c f =>
    rw [operator,LinearMap.liftBaseChange_tmul,map_smul]
    change c • eval x (h.component k f) = _
    rw [component_eval,Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [eval_tmul,smul_eq_mul,mul_smul_comm,mul_smul_comm,mul_comm]
  | add f g hf hg =>
    simp only [map_add,hf,hg,mul_add,Finset.sum_add_distrib]

theorem coefficient_operator (k : ℕ) (l : A →ₗ[ℝ] ℝ) (c : A) (f : ↥(localized Y)) :
    coefficient l (h.operator k (c ⊗ₜ[ℝ] f)) =
      (h (l.comp (LinearMap.mulRight ℝ c))).scalar k f := by
  refine Subtype.ext (funext fun x => ?_)
  rw [←eval_coefficient,eval_operator,map_sum,RegularRow.scalar_apply,action]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [eval_tmul,mul_smul_comm,map_smul,smul_eq_mul,mul_comm]
  rfl

end RegularFamily
end UniqueCFT.Report.Null.Resampling
end
