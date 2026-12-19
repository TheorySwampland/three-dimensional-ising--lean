module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Field
public import StressTensor.IsingIII.RealTime.Joint.Locality
public import StressTensor.IsingIII.RealTime.Spectrum.Joint
public import StressTensor.IsingIII.StarCore.Algebra

/-! Pure real magnetic words recover both the original Hilbert space
and the scalar graph net. Enlarging the field domain to smooth vectors
does not change this net. The sum of the real tensor smearings is taken
on that very domain before closure. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsMagneticRepresentation)
open QFTInfra.WightmanAxiom (IsAffiliated)

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) {n : ℕ}

theorem scalar_original (v : List RealTest) :
    (D.joint M).scalarVector none v = GNS.vector R v :=
  D.joint_original M v

theorem scalar_magnetic : StarCore.Magnetic (D.joint M) none :=
  StarCore.magnetic_iff_scalar.mpr ⟨rfl,D.scalar_original M⟩

theorem scalar_span :
    Submodule.span ℂ (Set.range ((D.joint M).scalarVector none)) = GNS.domain R := by
  rw [funext (D.scalar_original M), Chain.polynomial_span]

theorem scalar_cyclic :
    Dense (Submodule.span ℂ (Set.range ((D.joint M).scalarVector none)) : Set (GNS.space R)) := by
  rw [D.scalar_span]
  exact GNS.dense_domain R

theorem scalar_algebra (O : Set (Point 2)) :
    (D.joint M).IsScalarAlgebra none O (Edge.localAlg R O) :=
  (D.scalar_magnetic M).scalarAlgebra O

theorem magnetic_representation :
    IsMagneticRepresentation R (D.joint M) (D.wightman M) (Edge.localAlg R) :=
  ⟨D.wightman_magnetic M,D.scalar_cyclic M,fun O _ => D.scalar_algebra M O⟩

theorem smear_real (f : Window) :
    (D.joint M).smearTensor stressLabel (fun a => JointField.complexify (f a)) =
      D.tensorOp M f := by
  refine LinearPMap.ext rfl ?_
  intro x hx _
  let J := D.joint M
  change (∑ k : Index, J.domain.subtype.comp (J.act (stressLabel k.1 k.2)
    (JointField.complexify (f k)))) (⟨x,hx⟩ : J.domain) = _
  rw [LinearMap.sum_apply]
  exact D.joint_tensor M f ⟨x,hx⟩

theorem smear_real_wedge (f : Window) (e : Circle) (b : Point 2)
    (hf : ∀ a, Edge.Supported (Schur.region e b) (f a)) :
    IsAffiliated ((D.joint M).smearTensor stressLabel (fun a => JointField.complexify (f a)))
      (Edge.localAlg R (Schur.region e b)) := by
  rw [D.smear_real]
  exact D.tensor_affiliated M f e b hf

end Source
end StressTensor.IsingIII.RealTime
end
