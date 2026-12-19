module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Window.Main
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Detection.Window

/-! The joint vacuum distribution determines the radial tensor and
the unique detector coefficient. The input identities are entirely
physical or scalar, on one common family of exterior open sets. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate
open MeasureTheory
open QFTInfra.WightmanAxiom (JointField)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (RealAffiliatedOn)
open QuarterTurn (toSphere)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)


variable {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}
    {s : FieldIdentity.Candidate J S} {O : Set (Point 2)}
    {u : Fin 3 → Fin 3 → Sphere (Probe.law η p)}

/-- Multiplication is on the linear side of each testing inner product. -/
def correct {μ : FieldLaw} (v : Fin 3 → Fin 3 → Sphere μ) (i j : Fin 3) : Sphere μ :=
  conj (RealTime.phase i j) • v i j

theorem RadialLimit.reads (hu : RadialLimit h p ha s O u) :
    Reads h p ha (observation h s.points) (correct u) := by
  intro n Y hY i j
  exact (inner_smul_right (embed (exterior h p ha Y)) (u i j) (conj (RealTime.phase i j))).trans
    (congrArg (conj (RealTime.phase i j) * ·) (hu.unit_pair h p ha i j hY))

theorem RadialLimit.proportional (hu : RadialLimit h p ha s O u)
    (hf : ScalarLaw box (observation h s.points)) (D : RealTime.Source h p ha) :
    ∃! c : ℂ, ∀ i j, correct u i j = c • embed (D.W (Matrix.single i j 1)) := by
  have he (i j : Fin 3) : Energy (Probe.scale h p) 3 (correct u i j) := (hu.energy i j).smul _
  obtain ⟨hr, hi⟩ := Reads.conserved h p ha (hu.reads h p ha) he (total h p ha) hf
  exact complex_proportional h p ha D.tensor D.nonzero (correct u) hr hi

theorem RadialLimit.detects (hu : RadialLimit h p ha s O u)
    (hf : ScalarLaw box (observation h s.points))
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model η R p) :
    ∃! c : ℂ, FieldIdentity.Detects h s.points (RealTime.bT D M) c :=
  detects_of_reads h p ha D M (hu.reads h p ha) (fun i j => (hu.energy i j).smul _) hf

/-- Only a magnetic chart inclusion, the original affiliation and dilation
laws, and the scalar identities are required to pass to field detection. -/
theorem detects_joint (s : FieldIdentity.Candidate J S)
    {O : Set (Point 2)} {N : VonNeumannAlgebra (GNS.space R)}
    (ho : IsOpen O) (hz : (0 : Point 2) ∈ O)
    (hN : Geometry.Wedge.conjugate (DoubleCone.Vh h) N ≤ Modular.Bisognano.right R)
    (hl : ∀ i j, RealAffiliatedOn J (S i j) O N)
    (hs : ∀ i j, ∀ r : ℝ, 0 < r →
      J.Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) r 3 (S i j))
    (hf : ScalarLaw box (observation h s.points))
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model η R p) :
    ∃! c : ℂ, FieldIdentity.Detects h s.points (RealTime.bT D M) c := by
  obtain ⟨u, hu, _⟩ := exists_unique_radial_limit h p ha s ho hz hN hl hs
  exact hu.detects h p ha hf D M

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
