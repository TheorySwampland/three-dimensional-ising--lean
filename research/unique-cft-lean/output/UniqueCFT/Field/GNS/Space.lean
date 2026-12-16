module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The cyclic Hilbert space of a positive word functional. Letters
represent Hermitian fields. Sesquilinearity is built on formal finite
complex combinations, and separated completion removes the null space
before completing. No faithfulness of the word kernel is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open UniformSpace
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*}

/-- The algebraic vacuum form of a family of word moments. -/
def form (m : List X → ℂ) (f g : List X →₀ ℂ) : ℂ :=
  f.sum fun u z => g.sum fun v w => conj z * w * m (u.reverse ++ v)

/-- A positive functional with the Hermitian symmetry of real fields. -/
structure Family (X : Type*) where
  moment : List X → ℂ
  hermitian : ∀ u v, conj (moment (v.reverse ++ u)) = moment (u.reverse ++ v)
  positive : ∀ f : List X →₀ ℂ, 0 ≤ (form moment f f).re

namespace Family

variable (m : Family X)

/-- A separate type keeps the seminorm specific to this functional. -/
def Polynomial (_m : Family X) := List X →₀ ℂ

instance : AddCommGroup m.Polynomial := inferInstanceAs (AddCommGroup (List X →₀ ℂ))
instance : Module ℂ m.Polynomial := inferInstanceAs (Module ℂ (List X →₀ ℂ))

def wrap : (List X →₀ ℂ) ≃ₗ[ℂ] m.Polynomial where
  toFun f := f
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance preInner : PreInnerProductSpace.Core ℂ m.Polynomial where
  inner f g := form m.moment (m.wrap.symm f) (m.wrap.symm g)
  conj_inner_symm f g := by
    unfold form
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum, map_mul, starRingEnd_self_apply, m.hermitian]
    simp only [mul_comm, mul_left_comm]
  re_inner_nonneg f := m.positive _
  add_left f g h := by
    rw [map_add]
    unfold form
    rw [Finsupp.sum_add_index'] <;> simp [map_add, add_mul, Finsupp.sum_add]
  smul_left f g c := by
    rw [map_smul]
    unfold form
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]

instance : SeminormedAddCommGroup m.Polynomial :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ m.Polynomial := InnerProductSpace.ofCore (preInner m)

/-- Hilbert completion with zero-norm vectors identified. -/
abbrev Space := Completion m.Polynomial

/-- The canonical map from formal finite linear combinations. -/
def lift : (List X →₀ ℂ) →ₗ[ℂ] m.Space :=
  (Completion.toComplL (S := ℂ)).toLinearMap.comp m.wrap.toLinearMap

/-- The vector represented by a field word. -/
def vector (u : List X) : m.Space := m.lift (.single u 1)

/-- Algebraic cyclic domain. -/
def domain : Submodule ℂ m.Space := LinearMap.range m.lift

theorem dense_lift : DenseRange m.lift :=
  Completion.denseRange_coe.comp m.wrap.surjective.denseRange (Completion.continuous_coe _)

theorem dense_domain : Dense (m.domain : Set m.Space) := m.dense_lift

theorem vector_mem (u : List X) : m.vector u ∈ m.domain :=
  ⟨.single u 1, rfl⟩

theorem inner_lift (f g : List X →₀ ℂ) :
    ⟪m.lift f, m.lift g⟫_ℂ = form m.moment f g :=
  Completion.inner_coe (m.wrap f) (m.wrap g)

theorem inner_vector (u v : List X) :
    ⟪m.vector u, m.vector v⟫_ℂ = m.moment (u.reverse ++ v) := by
  rw [vector, vector, inner_lift, form]
  simp [Finsupp.sum_single_index]

theorem lift_single (u : List X) (a : ℂ) :
    m.lift (.single u a) = a • m.vector u := by
  rw [vector, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

end Family
end UniqueCFT.GNS
end
