module

public import UniqueCFT.Conformal.Transfer.RealityTime
public import UniqueCFT.Conformal.Transfer.RealityNet
public import UniqueCFT.Conformal.Domain.PlanarNet

/-! Transport the ordinary conjugation and the reality of the net from
the plane record to the Wightman realization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy.PulseWord.Algebra Entropy.Planar
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum.Wick

theorem image_represent {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : Conjugation E) (K : Conjugation H) (u v : E ≃ₗᵢ[ℂ] H)
    (h : ∀ x, K.act (u x) = v (J.act x)) (A : VonNeumannAlgebra E) :
    K.image (represent u A) = represent v (J.image A) := by
  have hs (z : H) : u.symm (K.act z) = J.act (v.symm z) := by
    apply u.injective
    apply K.act.injective
    rw [u.apply_symm_apply, K.twice, h, J.twice, v.apply_symm_apply]
  apply VonNeumannAlgebra.ext
  intro X
  have he : u.conjStarAlgEquiv.symm (K.push X) = J.push (v.conjStarAlgEquiv.symm X) := by
    apply ContinuousLinearMap.ext
    intro y
    change u.symm (K.act (X (K.act (u y)))) = J.act (v.symm (X (v (J.act y))))
    rw [h,hs]
  rw [Conjugation.mem_image,mem_represent,mem_represent,Conjugation.mem_image,he]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

def timeConjugation : Conjugation (GNS.space R) where
  act := {
    toFun := reverseVector hμ hR
    invFun := reverseVector hμ hR
    left_inv := reverse_twice hμ hR
    right_inv := reverse_twice hμ hR
    map_add' := fun x y => by simp only [reverseVector, map_add]
    map_smul' := fun c x => by simp only [reverseVector, map_smul, map_smulₛₗ]
    norm_map' := fun x => by
      change ‖reverseVector hμ hR x‖ = ‖x‖
      simp only [reverseVector, LinearIsometryEquiv.norm_map] }
  twice := reverse_twice hμ hR
  inner_eq := reverse_inner hμ hR

theorem timeConjugation_vacuum :
    (timeConjugation hμ hR).act (GNS.vacuum R) = GNS.vacuum R := by
  apply (identification hμ hR).injective
  change identification hμ hR (reverseVector hμ hR _) = _
  rw [identify_reverse,identification_vacuum,planeConjugation_vacuum]

theorem timeConjugation_plane (D : Records μ) (U : Set ℂ) :
    (timeConjugation hμ hR).image (planeReading hμ hR D U) = planeReading hμ hR D U := by
  let e := (identification hμ hR).symm
  have he (x) : (timeConjugation hμ hR).act (e x) = e ((planeConjugation μ).act x) := by
    change reverseVector hμ hR ((identification hμ hR).symm x) = _
    rw [reverseVector, LinearIsometryEquiv.apply_symm_apply]
  exact (image_represent _ _ e e he (D.net U)).trans (congrArg (represent e)
    (planeConjugation_net D U))

end UniqueCFT.StripWindow.Interior
end
