module

public import StressTensor.IsingIII.Tilt.Original.Extension
public import StressTensor.IsingIII.FieldIdentity.Actual
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition.Action
import UniqueCFT.Conformal.Diamond.FutureRegion

/-! The original scalar field and all nine stress entries are local in
the same magnetic algebra of each double cone. The scalar assertion
uses its complex smearing on the physical domain. The stress entries
use the component affiliation of the realization. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Label stressLabel IsTensorField Realizes ExtendsStress doubleCone)

open UniqueCFT UniqueCFT.GNS.Spectrum
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward (LocalLabels)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)

private theorem open_doubleCone (u v : Point 2) : IsOpen (doubleCone u v) :=
  (Diamond.Future.isOpen_cone.preimage (continuous_id.sub (continuous_const (y := u)))).inter
    (Diamond.Future.isOpen_cone.preimage ((continuous_const (y := v)).sub continuous_id))

/-- Every label itself is affiliated for compact complex smears. -/
theorem original_affiliated {K : MixedKernel} {W : JointDistribution 2 Label}
    (hr : Realizes R Δ K (D.joint M) W (Edge.localAlg R)) (l : Label)
    (u v : Point 2) (huv : v - u ∈ openFutureCone 2) :
    (D.joint M).AffiliatedOn l (doubleCone u v) (Edge.localAlg R (doubleCone u v)) := by
  rcases standard_cover l with rfl | ⟨i, j, rfl⟩
  · exact D.magnetic_affiliated_on M (open_doubleCone u v)
  exact hr.component u v huv i j

/-- No restriction on a word in the original labels, including
repeated letters and the empty word, is needed for local detection. -/
theorem original_local_labels {K : MixedKernel} {W : JointDistribution 2 Label}
    (hr : Realizes R Δ K (D.joint M) W (Edge.localAlg R)) (n : ℕ) (l : Fin n → Label) :
    LocalLabels (D.joint M) (Edge.localAlg R) l :=
  fun i u v huv => Or.inl (original_affiliated D M hr (l i) u v huv)

/-- The original distribution, both distinguished fields and the net
are unchanged when the extension and local-label conditions are used
together. -/
theorem original_extension {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ExtendsStress (D.joint M) (D.joint M) none stressLabel (D.wightman M) ∧
    ∀ (n : ℕ) (l : Fin n → Label), LocalLabels (D.joint M) (Edge.localAlg R) l := by
  have hr := FieldIdentity.realizes D M hℓ hT
  exact ⟨realizes_extends_self hr, original_local_labels D M hr⟩

set_option pp.proofs true

#check @LocalLabels
#check @original_affiliated
#print axioms original_affiliated
#check @original_local_labels
#print axioms original_local_labels
#check @original_extension
#print axioms original_extension

end StressTensor.IsingIII.Tilt
end
