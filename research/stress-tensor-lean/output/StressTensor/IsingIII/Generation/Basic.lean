module

public import QFTInfra.WightmanAxiom.LocalAlgebra
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Vacuum vectors of pure stress words in a joint field. The empty
word is included. The two ordered indices of a stress letter are
independent, and the tensor is smeared on the given common domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField)
open scoped Topology InnerProductSpace SchwartzMap

abbrev Letter := JointField.Letter 2 (Fin 3 × Fin 3)
abbrev Word := List Letter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} (J : JointField 2 H Λ) (S : JointField.TensorLabel 2 Λ)

/-- The displayed order of the list is the operator order. -/
def vector (w : Word) : H :=
  J.vector (w.map (fun q => (S q.1.1 q.1.2, q.2)))

def polynomial : Submodule ℂ H := Submodule.span ℂ (Set.range (vector J S))

def space : Submodule ℂ H := (polynomial J S).topologicalClosure

def localSpace (O : Set (Point 2)) : Submodule ℂ H :=
  (Submodule.span ℂ ((vector J S) '' {w | JointField.IsLocalWord O w})).topologicalClosure

theorem vector_nil : vector J S [] = J.vacuum.val := rfl

theorem vector_domain (w : Word) : vector J S w ∈ J.domain :=
  (J.word (w.map fun q => (S q.1.1 q.1.2, q.2)) J.vacuum).property

theorem vector_cons (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (w : Word) :
    vector J S (((i,j),f) :: w) = (J.act (S i j) f ⟨vector J S w, vector_domain J S w⟩).val := by
  rw [vector, List.map_cons, JointField.vector, JointField.word, List.map_cons, List.prod_cons]
  rfl

theorem vector_mem (w : Word) : vector J S w ∈ polynomial J S :=
  Submodule.subset_span (Set.mem_range_self w)

theorem polynomial_domain : polynomial J S ≤ J.domain :=
  Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact vector_domain J S w)

theorem polynomial_le : polynomial J S ≤ space J S := Submodule.le_topologicalClosure _

theorem vacuum_mem : J.vacuum.val ∈ space J S :=
  polynomial_le J S (vector_mem J S [])

theorem localSpace_le (O : Set (Point 2)) : localSpace J S O ≤ space J S :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_subset_range _ _))

theorem space_closed : IsClosed (space J S : Set H) := Submodule.isClosed_topologicalClosure _

theorem space_induction {P : H → Prop} (hc : IsClosed {x | P x}) (hv : ∀ w, P (vector J S w))
    (h₀ : P 0) (ha : ∀ x y, P x → P y → P (x + y)) (hm : ∀ c : ℂ, ∀ x, P x → P (c • x))
    {x : H} (hx : x ∈ space J S) : P x := by
  apply hc.closure_subset_iff.mpr _ hx
  intro y hy
  change P y
  change y ∈ Submodule.span ℂ (Set.range (vector J S)) at hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨w,rfl⟩ := hy; exact hv w
  | zero => exact h₀
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul c x _ hx => exact hm c x hx

theorem orthogonal_iff {x : H} :
    x ∈ (space J S)ᗮ ↔ ∀ w, ⟪vector J S w, x⟫_ℂ = 0 := by
  refine ⟨fun hx w => (Submodule.mem_orthogonal _ _).mp hx _
    (polynomial_le J S (vector_mem J S w)), fun hx => ?_⟩
  exact (Submodule.mem_orthogonal _ _).mpr fun _ hy =>
    space_induction J S (P := fun z => ⟪z,x⟫_ℂ = 0)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      hx (inner_zero_left _) (fun _ _ ha hb => by rw [inner_add_left, ha, hb, zero_add])
      (fun _ _ ha => by rw [inner_smul_left, ha, mul_zero]) hy

variable [CompleteSpace H]

/-- Orthogonal projection on the original Hilbert space. -/
def projection : H →L[ℂ] H := by
  let _ : CompleteSpace (space J S) := (space_closed J S).completeSpace_coe
  exact (space J S).starProjection

theorem projection_star : IsStarProjection (projection J S) := by
  let _ : CompleteSpace (space J S) := (space_closed J S).completeSpace_coe
  exact isStarProjection_starProjection (U := space J S)

theorem projection_mem (x : H) : projection J S x ∈ space J S := by
  let _ : CompleteSpace (space J S) := (space_closed J S).completeSpace_coe
  exact (space J S).starProjection_apply_mem x

theorem projection_iff {x : H} : projection J S x = x ↔ x ∈ space J S := by
  let _ : CompleteSpace (space J S) := (space_closed J S).completeSpace_coe
  exact Submodule.starProjection_eq_self_iff

theorem projection_vacuum : projection J S J.vacuum.val = J.vacuum.val :=
  (projection_iff J S).mpr (vacuum_mem J S)

theorem projection_inner (x y : H) : ⟪projection J S x, y⟫_ℂ = ⟪x, projection J S y⟫_ℂ := by
  let _ : CompleteSpace (space J S) := (space_closed J S).completeSpace_coe
  exact (space J S).inner_starProjection_left_eq_right _ _

theorem projection_sub (x : H) : x - projection J S x ∈ (space J S)ᗮ := by
  let _ : CompleteSpace (space J S) := (space_closed J S).completeSpace_coe
  exact Submodule.sub_starProjection_mem_orthogonal _

end StressTensor.IsingIII.Generation
end
