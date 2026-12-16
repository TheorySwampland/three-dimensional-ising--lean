module

public import UniqueCFT.Field.Scale
public import UniqueCFT.Limit.Classification.Ratio
import IsingI.Rescale
import IsingI.Uniqueness

/-! A full weak limit, its reconstruction and its dilation law classify every
nonzero weak subsequential limit in arbitrary positive lattice units. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}

/-- Only a full weak limit is needed here. A positive reflected pairing
certifies nondegeneracy and fixes both the multiplier and the dimension. -/
theorem classifies_of_weak_limit (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ)
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ) :
    ClassifiesNonzeroLimits ν z μ R Δ := by
  have hn : IsNonzeroLaw μ := by
    intro hzero
    obtain ⟨f, _, _, hp⟩ := hR.1
    rw [hzero] at hp
    simp at hp
  intro a w η ha hw hη
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  have hz : IsWeakFieldLimit ν atTop a z μ := ⟨ht.eventually hl.1, hl.2.comp ht⟩
  obtain ⟨c, hr, he⟩ := ratio_of_two_nonzero_limits ha hz hn hw hη
  obtain ⟨T, hT, htW⟩ := IsingI.reconstruction_scale hR c.property
  subst η
  refine ⟨c, hr, ?_, ?_, ⟨T, hT⟩, ?_⟩
  · intro b
    exact ⟨fun hb => rescale_injective hR.1 hb.symm, fun h => h ▸ rfl⟩
  · intro δ
    have hd := scale_covariant_rescale hs (c : ℝ)
    exact ⟨fun hδ => scale_dimension_unique hT.1 hδ hd, fun h => h ▸ hd⟩
  · intro S hS
    rw [IsingI.reconstruction_unique hT hS]
    exact htW

/-- Classification uses neither conformal covariance nor the numerical value
of the two-point coefficient of the chosen full field. -/
theorem classifies_nonzero_limits (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hq : IsNonGaussianQuantumField μ R) (hs : IsScaleCovariant μ Δ) :
    ClassifiesNonzeroLimits ν z μ R Δ :=
  classifies_of_weak_limit hl.1 hq.reconstruction hs

end UniqueCFT
end
