module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import IsingI.Cluster

/-!
# Uniqueness for a fixed limiting field law

Real product moments determine the joint distributions, including on the
coincidence diagonals. Restriction gives a common Schwinger family, so the
uniqueness of its Wick partner applies to any two reconstructions of the law.
-/

@[expose] public section
noncomputable section
namespace IsingI

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eq_of_eqOn_realTensors)

variable {μ : FieldLaw}

/-- The same law has only one collection of full moment distributions. -/
theorem momentDistribution_unique {M N : MomentDistribution}
    (hM : RepresentsFieldMoments μ M) (hN : RepresentsFieldMoments μ N) : M = N := by
  have hm : ConstructiveQFT.Model.Ising3D.ScalingLimit.RepresentsFieldMoments μ M := hM
  have hn : ConstructiveQFT.Model.Ising3D.ScalingLimit.RepresentsFieldMoments μ N := hN
  funext n
  exact eq_of_eqOn_realTensors schwartzTensorDensity fun _ _ h =>
    (hm.apply_realTensor h).trans (hn.apply_realTensor h).symm

/-- Restriction to the flat tests preserves the identity of the distributions. -/
theorem schwingerFamily_unique {E F : OS 2 E2.InteriorPositiveTime E4.Schwartz}
    (hE : IsSchwingerFamilyOf μ E) (hF : IsSchwingerFamilyOf μ F) : E.S = F.S := by
  obtain ⟨M, hm, _, he, _⟩ := hE
  obtain ⟨N, hn, _, hf, _⟩ := hF
  funext n f
  rw [he, hf, momentDistribution_unique hm hn]

/-- The Wightman distributions are uniquely determined by the given law. -/
theorem reconstruction_unique {R T : WightmanFamily 2}
    (hR : IsWightmanReconstruction μ R) (hT : IsWightmanReconstruction μ T) :
    T.W = R.W := by
  obtain ⟨_, E, hE, _, _, hu, _⟩ := hR
  obtain ⟨_, F, hF, hw, _⟩ := hT
  apply hu T.W
  rwa [schwingerFamily_unique hE hF]

/-- Proof irrelevance upgrades equality of the distributions to equality of
the reconstructed families with their analytic and axiomatic properties. -/
theorem reconstruction_eq {R T : WightmanFamily 2}
    (hR : IsWightmanReconstruction μ R) (hT : IsWightmanReconstruction μ T) : T = R := by
  have hw := reconstruction_unique hR hT
  cases R
  cases T
  cases hw
  rfl

end IsingI
end
