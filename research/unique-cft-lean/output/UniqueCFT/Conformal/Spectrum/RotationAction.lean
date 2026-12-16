module

public import UniqueCFT.Conformal.Spectrum.Rotation
public import UniqueCFT.Field.Spectrum.Gram

/-! The rotation of spatial coordinates is implemented on real test
words by the ordinary Wightman invariance axiom. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.SpatialRotation

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D UniqueCFT.Geometry Matrix

def letter (a : Circle) : RealTest ≃ RealTest where
  toFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (physical a).symm
  invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (physical a)
  left_inv := fun f => by
    apply SchwartzMap.ext
    intro x
    change f ((physical a).symm (physical a x)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  right_inv := fun f => by
    apply SchwartzMap.ext
    intro x
    change f (physical a ((physical a).symm x)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]

theorem letter_apply (a : Circle) (f : RealTest) (x : Point 2) :
    letter a f x = f (metricAdjoint (matrix a) *ᵥ x) := by
  rw [adjoint]
  rfl

variable (R : WightmanFamily 2)

theorem preserves (a : Circle) : (family R).Preserves (letter a) := by
  intro u
  let g : Test 2 u.length := SchwartzMap.productTensor fun i =>
    SchwartzMap.postcompCLM Complex.ofRealCLM (letter a (u.get i))
  have hg (x : Config 2 u.length) : g x = ∏ i, (letter a (u.get i) (x i) : ℂ) := by
    unfold g
    rw [SchwartzMap.productTensor_apply]
    rfl
  change moment R.W (u.map (letter a)) = moment R.W u
  rw [moment_map _ u _ g hg,moment]
  symm
  apply R.axioms.invariant.2 _ (matrix a) (proper a)
  intro x
  simp only [hg,tensor_apply,letter_apply]

def unitary (a : Circle) : Wedge.Motion (space R) :=
  LinearIsometryEquiv.ofSurjective (preserves R a).action
    ((Wick.total_words R).surjective _ fun u => by
      refine ⟨vector R (u.map (letter a).symm), ?_⟩
      change (preserves R a).action ((family R).vector _) = _
      rw [(preserves R a).action_vector,List.map_map]
      simp [vector])

theorem relabel (a : Circle) : Edge.Relabel R (unitary R a) (letter a) :=
  (preserves R a).action_vector

theorem vacuum_fixed (a : Circle) : unitary R a (vacuum R) = vacuum R := relabel R a []

theorem physical_image (a : Circle) (S : Set (Point 2)) :
    Wedge.conjugate (unitary R a) (Edge.localAlg R S) =
      Edge.localAlg R (physical a '' S) :=
  (relabel R a).localAlg fun f =>
    Edge.supported_precompose (physical a).toHomeomorph (f := f) (f' := letter a f) (fun _ => rfl)

theorem image (a : Circle) (S : Set Wedge.Point) :
    Wedge.conjugate (unitary R a) (Edge.localAlg R (Diamond.nullFrame ⁻¹' S)) =
      Edge.localAlg R (Diamond.nullFrame ⁻¹' (turn a '' S)) := by
  rw [physical_image]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨Diamond.nullFrame y,hy,?_⟩
    change Diamond.nullFrame (physical a (Diamond.nullFrame.symm (Diamond.nullFrame y))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  · rintro ⟨y,hy,he⟩
    exact ⟨Diamond.nullFrame.symm y,by simpa only [Set.mem_preimage,
      ContinuousLinearEquiv.apply_symm_apply] using hy,Diamond.nullFrame.injective he⟩

end UniqueCFT.GNS.Spectrum.SpatialRotation
end
