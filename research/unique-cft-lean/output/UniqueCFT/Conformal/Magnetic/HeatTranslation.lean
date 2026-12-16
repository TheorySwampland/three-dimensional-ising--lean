module

public import UniqueCFT.Conformal.Magnetic.HeatShift
public import UniqueCFT.Conformal.Magnetic.HeatWord

/-! The tangential translations of the Wightman reconstruction are
literally the pullbacks by Euclidean spatial shifts on the initial
plane. This is an equality of ambient L² vectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Coupling QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic.Plane (Place join)

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {n : ℕ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

theorem spatialWord_vector (y : Place) (v : OrderedTest n) :
    slide hμ y (v.vector hμ) = (spatialWord y v).vector hμ := by
  apply Lp.ext
  have hm := shift_preserving hμ (join 0 y)
  refine (Lp.coeFn_compMeasurePreserving _ hm).trans ?_
  exact (hm.quasiMeasurePreserving.ae_eq_comp (v.vector_ae hμ)).trans
    ((spatialWord y v).vector_ae hμ).symm

theorem identification_spatial_word (y : Place) (v : OrderedTest n) :
    (identification hμ hR (translation R (join 0 y) ((actualPair hR).word v))).val =
      slide hμ y (identification hμ hR ((actualPair hR).word v)).val := by
  rw [(actualPair hR).spatial_word, identification_word, identification_word]
  change ((plane μ).orthogonalProjectionOnto ((spatialWord y v).vector hμ)).val = _
  rw [← spatialWord_vector, slide_project]
  rfl

theorem identification_spatial (y : Place) (ξ : space R) :
    (identification hμ hR (translation R (join 0 y) ξ)).val =
      Lp.compMeasurePreservingₗᵢ ℂ (Coupling.shift (join 0 y)) (shift_preserving hμ _)
        (identification hμ hR ξ).val := by
  let J := (plane μ).subtypeL.comp (identification hμ hR).toContinuousLinearEquiv.toContinuousLinearMap
  let L := J.comp (translation R (join 0 y))
  let M := (slide hμ y).toContinuousLinearMap.comp J
  change L ξ = M ξ
  refine (actualPair hR).total_words.induction (isClosed_eq L.continuous M.continuous)
    (fun u => identification_spatial_word hμ hR y u.2) ?_ ?_ ?_ ξ
  · rw [map_zero, map_zero]
  · intro x z hx hz
    rw [map_add, map_add, hx, hz]
  · intro c x hx
    rw [map_smul, map_smul, hx]

end UniqueCFT.GNS.Spectrum.Wick
end
