module

public import IsingI.Bridge
import NonzeroQFT.ProbeLimit

/-! A common sequence for every variance normalization. The selection of
radii precedes the choice of the normalization test. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (NormalizationProbe PositiveFourthLimit inverseScale)

/-- Retain the test, nonnegativity and nonvanishing in the older interface. -/
def asProbe (p : NormalizationTest) : NormalizationProbe :=
  ⟨p.test, p.nonnegative, p.nonzero⟩

/-- The field law at a prescribed normalization has both the strict fourth
moment estimates and clustering of polynomial observables. -/
structure ProbeLimit (ν : CriticalState) (p : NormalizationTest) (N : ℕ → ℕ)
    (μ : FieldLaw) : Prop where
  fourth : PositiveFourthLimit ν (asProbe p) N μ
  cluster : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ

namespace ProbeLimit

variable {ν : CriticalState} {p : NormalizationTest} {N : ℕ → ℕ} {μ : FieldLaw}

theorem subsequential (h : ProbeLimit ν p N μ) :
    IsSubsequentialScalingLimit ν p (inverseScale N) μ := h.fourth.tangent

theorem moments (h : ProbeLimit ν p N μ) :
    MixedMomentsConverge ν p (inverseScale N) μ := h.fourth.moments

theorem normalized (h : ProbeLimit ν p N μ) :
    IsVarianceNormalized p μ := h.fourth.normalized

theorem pairing (h : ProbeLimit ν p N μ) : HasPositiveReflectedPairing μ :=
  h.fourth.qft.2.2.2

theorem marginal (h : ProbeLimit ν p N μ) : HasNonGaussianMarginal μ :=
  ⟨p.test, h.fourth.not_gaussian p.test p.nonnegative p.nonzero⟩

/-- The positive reflected pairing prevents degeneracy of the lattice
normalization on the tail of this same sequence. -/
theorem eventually (h : ProbeLimit ν p N μ) :
    ∀ᶠ j in atTop, IsMagnetizationAtMesh (inverseScale N j) ∧
      0 < normalization ν p (inverseScale N j) := by
  obtain ⟨_, hz⟩ := h.fourth.fieldLimit
  exact hz.1.1.and (h.fourth.moments.eventually_normalization_pos h.fourth.qft.2.2.2)

theorem qft (h : ProbeLimit ν p N μ) {R : QFTInfra.WightmanAxiom.WightmanFamily 2}
    (hr : IsWightmanReconstruction μ R) : IsQFTLimit ν p (inverseScale N) μ R :=
  ⟨h.subsequential, h.eventually, h.moments, h.normalized, hr⟩

end ProbeLimit

/-- The common sequence works simultaneously for all nonnegative, nonzero
real Schwartz tests. Rescaling by a constant preserves polynomial clustering. -/
theorem exists_common_mesh (ν : CriticalState) :
    ∃ N : ℕ → ℕ, ∀ p : NormalizationTest, ∃ μ : FieldLaw, ProbeLimit ν p N μ := by
  obtain ⟨N, μ, ht, hb, hd⟩ := AtlasTangent.exists_tangent_with_decay ν
  refine ⟨N, fun p => ?_⟩
  obtain ⟨c, _, hp⟩ := AtlasTangent.changeProbe ht hb (asProbe p)
  exact ⟨μ.map (fun ω => c • ω), hp,
    AtlasTangent.polynomialCluster_smul (AtlasTangent.polynomialCluster ht hd) c⟩

end IsingI
end
