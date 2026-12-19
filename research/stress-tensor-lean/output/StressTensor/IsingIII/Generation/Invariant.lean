module

public import StressTensor.IsingIII.Generation.Basic

/-! Polynomial covariance gives an invariant projection without an
assumption on the transformation law of a restricted stress net. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField)
open scoped Topology InnerProductSpace SchwartzMap
open QFTInfra.Foundation.Minkowski

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} (J : JointField 2 H Λ) (S : JointField.TensorLabel 2 Λ)

theorem polynomial_act (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (x : J.domain)
    (hx : x.val ∈ polynomial J S) : (J.act (S i j) f x).val ∈ polynomial J S := by
  suffices he : ∀ y ∈ Submodule.span ℂ (Set.range (vector J S)), ∀ hy : y ∈ J.domain,
      (J.act (S i j) f ⟨y, hy⟩).val ∈ polynomial J S from he x.val hx x.property
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    intro _
    rw [← vector_cons]
    exact vector_mem J S _
  | zero =>
    intro _
    change (J.act (S i j) f 0).val ∈ polynomial J S
    rw [map_zero, Submodule.coe_zero]
    exact zero_mem _
  | add u v hu hv iu iv =>
    intro _
    have a := polynomial_domain J S hu
    have b := polynomial_domain J S hv
    change (J.act (S i j) f (⟨u,a⟩ + ⟨v,b⟩)).val ∈ polynomial J S
    rw [map_add, Submodule.coe_add]
    exact (polynomial J S).add_mem (iu a) (iv b)
  | smul c u hu iu =>
    intro _
    have a := polynomial_domain J S hu
    change (J.act (S i j) f (c • (⟨u,a⟩ : J.domain))).val ∈ polynomial J S
    rw [map_smul, Submodule.coe_smul_of_tower]
    exact (polynomial J S).smul_mem _ (iu a)

variable {U : H ≃ₗᵢ[ℂ] H}

/-- A unitary carries every pure stress word into their finite span. -/
def PreservesWords (U : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ w, U (vector J S w) ∈ polynomial J S

theorem preserves_of_letters (hΩ : U J.vacuum.val = J.vacuum.val)
    (hc : ∀ i j f, ∀ x y : J.domain, U x.val = y.val → y.val ∈ polynomial J S →
      U (J.act (S i j) f x).val ∈ polynomial J S) : PreservesWords J S U := by
  intro w
  induction w with
  | nil => rw [vector_nil, hΩ]; exact vector_mem J S []
  | cons a w ih =>
    obtain ⟨⟨i,j⟩,f⟩ := a
    rw [vector_cons]
    exact hc i j f _ ⟨_, polynomial_domain J S ih⟩ rfl ih

theorem preserves_translation {a : Point 2} (hΩ : U J.vacuum.val = J.vacuum.val)
    (ht : ∀ i j, J.Translates U a (S i j)) : PreservesWords J S U := by
  apply preserves_of_letters J S hΩ
  intro i j f x y he hy
  rw [ht i j f (f.compSubConstCLM ℂ a) (fun _ => rfl) x y he]
  exact polynomial_act J S i j _ y hy

theorem preserves_tensor {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hΩ : U J.vacuum.val = J.vacuum.val) (ht : J.TransformsTensor U L S)
    (e : Point 2 ≃L[ℝ] Point 2) (he : ∀ x, e x = (metricAdjoint L).mulVec x) :
    PreservesWords J S U := by
  apply preserves_of_letters J S hΩ
  intro i j f x y hxy hy
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  have hg (v : Point 2) : g v = f ((metricAdjoint L).mulVec v) :=
    congrArg f (he v)
  rw [ht f g hg x y hxy i j]
  exact Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ =>
    (polynomial J S).smul_mem _ (polynomial_act J S r s g y hy)

theorem preserves_scale {r d : ℝ} (hΩ : U J.vacuum.val = J.vacuum.val)
    (ht : ∀ i j, J.Scales U r d (S i j)) : PreservesWords J S U := by
  apply preserves_of_letters J S hΩ
  intro i j f x y he hy
  have hr := (ht i j).1
  let e : Point 2 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.smulLeft
    (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))
  let g := (↑(r ^ (d - (↑(2 : ℕ) + 1 : ℝ)) : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  rw [(ht i j).2 f g (fun _ => rfl) x y he]
  exact polynomial_act J S i j g y hy

variable {J S}

theorem PreservesWords.maps (hu : PreservesWords J S U) {x : H} (hx : x ∈ space J S) :
    U x ∈ space J S :=
  space_induction J S (P := fun y => U y ∈ space J S)
    ((space_closed J S).preimage U.continuous) (fun w => polynomial_le J S (hu w))
    (by rw [map_zero]; exact zero_mem _)
    (fun _ _ h k => by rw [map_add]; exact (space J S).add_mem h k)
    (fun _ _ h => by rw [map_smul]; exact (space J S).smul_mem _ h) hx

theorem PreservesWords.orthogonal (hu : PreservesWords J S U.symm)
    {x : H} (hx : x ∈ (space J S)ᗮ) : U x ∈ (space J S)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  rw [← U.symm.inner_map_map, U.symm_apply_apply]
  exact (Submodule.mem_orthogonal _ _).mp hx _ (hu.maps hy)

theorem PreservesWords.commutes [CompleteSpace H] (hu : PreservesWords J S U)
    (hv : PreservesWords J S U.symm) (x : H) :
    projection J S (U x) = U (projection J S x) := by
  let _ : CompleteSpace (space J S) := (space_closed J S).completeSpace_coe
  have hz := hv.orthogonal (projection_sub J S x)
  rw [map_sub] at hz
  exact Submodule.eq_starProjection_of_mem_orthogonal (hu.maps (projection_mem J S x)) hz

end StressTensor.IsingIII.Generation
end
