module

public import StressTensor.IsingIII.Generation.Invariant
public import QFTInfra.WightmanAxiom.Affiliation

/-! Reduction of all stress fields by the polynomial projection.
It suffices that the projection preserves the common field domain.
Adjointness first handles vectors perpendicular to the words, then
handles vectors in the closed span by testing their perpendicular part. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField)
open scoped Topology InnerProductSpace SchwartzMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} (J : JointField 2 H Λ) (S : JointField.TensorLabel 2 Λ)
variable (hJ : J.IsRegular) (hS : ∀ i j, J.adjoint (S i j) = S i j)

include hJ hS

theorem act_orthogonal (i j : Fin 3) (f : 𝓢(Point 2, ℂ))
    (x : J.domain) (hx : x.val ∈ (space J S)ᗮ) :
    (J.act (S i j) f x).val ∈ (space J S)ᗮ := by
  apply (orthogonal_iff J S).mpr
  intro w
  apply inner_eq_zero_symm.mp
  have hi := hJ.adjoint (S i j) f x ⟨vector J S w, vector_domain J S w⟩
  rw [hS] at hi
  refine hi.trans ?_
  exact (Submodule.mem_orthogonal' _ _).mp hx _ (polynomial_le J S
    (polynomial_act J S i j _ _ (vector_mem J S w)))

variable [CompleteSpace H] (hd : ∀ x : J.domain, projection J S x.val ∈ J.domain)

include hd

theorem act_mem (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (x : J.domain)
    (hx : x.val ∈ space J S) : (J.act (S i j) f x).val ∈ space J S := by
  let y := J.act (S i j) f x
  let z : J.domain := y - ⟨_, hd y⟩
  have hz : z.val ∈ (space J S)ᗮ := projection_sub J S _
  have h₁ : ⟪y.val, z.val⟫_ℂ = 0 := by
    have h := hJ.adjoint (S i j) f x z
    rw [hS] at h
    exact h.trans ((Submodule.mem_orthogonal _ _).mp
      (act_orthogonal J S hJ hS i j _ z hz) _ hx)
  have h₂ := (Submodule.mem_orthogonal _ _).mp hz _ (projection_mem J S y.val)
  have he : z.val = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change ⟪y.val - projection J S y.val, z.val⟫_ℂ = 0
    rw [inner_sub_left, h₁, h₂, sub_self]
  exact (projection_iff J S).mp (sub_eq_zero.mp he).symm

theorem projection_act (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (x : J.domain) :
    projection J S (J.act (S i j) f x).val =
      (J.act (S i j) f ⟨_, hd x⟩).val := by
  let _ : CompleteSpace (space J S) := (space_closed J S).completeSpace_coe
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (act_mem J S hJ hS hd i j f ⟨_, hd x⟩ (projection_mem J S _)) ?_
  have hu := act_orthogonal J S hJ hS i j f (x - ⟨_, hd x⟩) (projection_sub J S x.val)
  rw [map_sub, Submodule.coe_sub] at hu
  exact hu

theorem projection_smear
    (f : Fin 3 × Fin 3 → 𝓢(Point 2, ℂ)) (x : J.domain) :
    projection J S (J.smearTensor S f x) = J.smearTensor S f ⟨_, hd x⟩ := by
  change projection J S ((∑ k : Fin 3 × Fin 3, J.domain.subtype.comp
    (J.act (S k.1 k.2) (f k))) x) =
    (∑ k : Fin 3 × Fin 3, J.domain.subtype.comp (J.act (S k.1 k.2) (f k))) ⟨_, hd x⟩
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => projection_act J S hJ hS hd k.1 k.2 (f k) x

theorem projection_graph (f : Fin 3 × Fin 3 → 𝓢(Point 2, ℂ))
    (hc : (J.smearTensor S f).IsClosable) :
    ∀ v ∈ (J.smearTensor S f).closure.graph,
      (projection J S v.1, projection J S v.2) ∈ (J.smearTensor S f).closure.graph := by
  let T := J.smearTensor S f
  let F := (projection J S).prodMap (projection J S)
  have hF : Set.MapsTo F (T.graph : Set _) (T.graph : Set _) := by
    intro v hv
    obtain ⟨x,rfl⟩ := T.mem_graph_iff'.mp hv
    change (projection J S x.val, projection J S (J.smearTensor S f x)) ∈ T.graph
    rw [projection_smear J S hJ hS hd f x]
    exact T.mem_graph ⟨_,hd x⟩
  rw [← hc.graph_closure_eq_closure_graph]
  exact hF.closure F.continuous

end StressTensor.IsingIII.Generation
end
