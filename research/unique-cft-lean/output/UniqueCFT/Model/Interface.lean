module

public import QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.Definition

/-! The target is expressed in the public vocabulary of the comparator.
This module contains no proposed lattice estimates and imports no challenge. -/

@[expose] public section
namespace UniqueCFT

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
open scoped Topology

/-- One field, in unit two-point normalization, realizes the full lattice
limit and classifies every nonzero weak limit in arbitrary field units. -/
def HasUniqueCFTLimit (ν : CriticalState) : Prop :=
  ∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ),
    IsFieldLimit ν (𝓝[>] 0) id z μ ∧ IsNonGaussianQuantumField μ R ∧
    IsNormalizedConformalField μ Δ ∧ ClassifiesNonzeroLimits ν z μ R Δ

end UniqueCFT
