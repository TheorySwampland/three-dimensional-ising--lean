module

public import UniqueCFT.Field.GNS.Space
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Hermitian fields act on the algebraic cyclic domain by prepending
a letter. Their adjoint relation is an identity of word moments and
therefore respects every null relation of the vacuum form. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open scoped InnerProductSpace

variable {X : Type*}

/-- Algebraic left multiplication on formal words. -/
def prepend (a : X) : (List X →₀ ℂ) →ₗ[ℂ] (List X →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (List.cons a)

@[simp] theorem prepend_single (a : X) (u : List X) (c : ℂ) :
    prepend a (.single u c) = .single (a :: u) c :=
  Finsupp.mapDomain_single

namespace Family

variable (m : Family X)

/-- Symmetry is exactly reversal of the left word. -/
theorem inner_prepend (a : X) (f g : List X →₀ ℂ) :
    ⟪m.lift (prepend a f), m.lift g⟫_ℂ = ⟪m.lift f, m.lift (prepend a g)⟫_ℂ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => simp only [map_add, inner_add_left, hf, hh]
  | single u c =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g h hg hh => simp only [map_add, inner_add_right, hg, hh]
    | single v d =>
      simp only [prepend_single, m.lift_single, inner_smul_left, inner_smul_right,
        m.inner_vector, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Prepending a field descends through the null quotient. -/
theorem lift_prepend_eq (a : X) {f g : List X →₀ ℂ} (h : m.lift f = m.lift g) :
    m.lift (prepend a f) = m.lift (prepend a g) := by
  apply m.dense_lift.eq_of_inner_left ℂ
  intro z
  rw [m.inner_prepend, m.inner_prepend, h]

/-- A linear choice of representatives, used only to define the quotient action. -/
def representative : m.domain →ₗ[ℂ] (List X →₀ ℂ) :=
  (m.lift.rangeRestrict.exists_rightInverse_of_surjective
    m.lift.range_rangeRestrict).choose

private theorem representative_spec (x : m.domain) : m.lift (m.representative x) = x.val := by
  have h := (m.lift.rangeRestrict.exists_rightInverse_of_surjective
    m.lift.range_rangeRestrict).choose_spec
  exact congrArg Subtype.val (DFunLike.congr_fun h x)

/-- The field is an endomorphism only of the dense algebraic domain. -/
def field (a : X) : Module.End ℂ m.domain :=
  m.lift.rangeRestrict.comp ((prepend a).comp m.representative)

theorem field_lift (a : X) (x : m.domain) {f : List X →₀ ℂ} (hx : x.val = m.lift f) :
    (m.field a x).val = m.lift (prepend a f) :=
  m.lift_prepend_eq a ((m.representative_spec x).trans hx)

theorem field_vector (a : X) (u : List X) :
    (m.field a ⟨m.vector u, m.vector_mem u⟩).val = m.vector (a :: u) := by
  rw [m.field_lift a _ (f := .single u 1) rfl, prepend_single]
  rfl

theorem field_symmetric (a : X) (x y : m.domain) :
    ⟪(m.field a x).val, y.val⟫_ℂ = ⟪x.val, (m.field a y).val⟫_ℂ := by
  change ⟪m.lift (prepend a (m.representative x)), y.val⟫_ℂ =
    ⟪x.val, m.lift (prepend a (m.representative y))⟫_ℂ
  simpa only [m.representative_spec] using m.inner_prepend a (m.representative x) (m.representative y)

/-- Any common-domain extension of the algebraic field, with no claim
about its arbitrary values outside that domain. -/
def Extends (A : X → m.Space → m.Space) : Prop :=
  ∀ a x, A a x.val = (m.field a x).val

/-- Every extension gives the same product action on vacuum words. -/
theorem Extends.vector {A : X → m.Space → m.Space} (h : m.Extends A) (a : X) (u : List X) :
    A a (m.vector u) = m.vector (a :: u) :=
  (h a ⟨_, m.vector_mem u⟩).trans (m.field_vector a u)

open scoped Classical in
/-- A total function representing the field solely on its algebraic
domain. Operator extensions may replace the off-domain branch. -/
def algebraicField (a : X) (x : m.Space) : m.Space :=
  if hx : x ∈ m.domain then (m.field a ⟨x, hx⟩).val else 0

theorem algebraicField_extends : m.Extends m.algebraicField := by
  intro a x
  simp [algebraicField, x.property]

end Family
end UniqueCFT.GNS
end
