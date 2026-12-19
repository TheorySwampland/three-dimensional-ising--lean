module

public import StressTensor.IsingIII.FieldIdentity.Realization
public import StressTensor.IsingIII.DoubleCone.Local

/-! # Intrinsic uniqueness in the original magnetic sector -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

variable (D : Source h p ha) (M : RealTime.Unit.Model μ R p)

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (UniqueLocalTensor IsTensorField LocallyRealAffiliated)

/-- No detection or radial assumption remains on the candidate. -/
theorem unique : UniqueLocalTensor (D.joint M) (Edge.localAlg R) Δ :=
  unique_of_inclusion D M (DoubleCone.Vh_local h).le

/-- Before closing graphs, one real coefficient already works on
every common input and against every vector of the physical space. -/
theorem matrix_elements {σ : Λ} {V : JointDistribution 2 Λ}
    (hY : IsTensorField J σ S Δ V)
    (hm : ∀ v, J.scalarVector σ v = GNS.vector R v)
    (hl : LocallyRealAffiliated J S (Edge.localAlg R)) :
    ∃ r : ℝ, ∀ f : ComplexWindow, (∀ k, HasCompactSupport ⇑(f k)) →
      ∀ (ξ : GNS.space R) (x : J.domain) (y : (D.joint M).domain), x.val = y.val →
        ⟪ξ, J.smearTensor S f x⟫_ℂ =
          (r : ℂ) * ⟪ξ, (D.joint M).smearTensor stressLabel f y⟫_ℂ := by
  let s := candidate_of_local hY hm hl
  have hd := RadialSpin.Intrinsic.detects_of_inclusion D M (DoubleCone.Vh_local h).le
    Λ J σ S V hY hm hl s
  obtain ⟨r,hr,_⟩ := s.real_detection D M hd
  exact ⟨r, fun _ hf => s.matrix_element D M hr hf⟩

end StressTensor.IsingIII.FieldIdentity
