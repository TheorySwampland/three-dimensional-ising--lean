module

public import StressTensor.IsingIII.StarCore.Transport.Existence
public import StressTensor.IsingIII.StarCore.Mixed
public import StressTensor.IsingIII.StarCore.Algebra
public import StressTensor.IsingIII.DoubleCone.Local
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Field

/-! Simultaneous magnetic approximation on the original net of every
chronological double cone. All charts here are obtained from the given
magnetic witness. No geometric transformation of extra fields is assumed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.PulseWord.Algebra
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open StressTensor.IsingIII.RealTime.Schur
open scoped Topology ComplexConjugate InnerProductSpace
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {Label : Type*} {R : WightmanFamily 2} {O : Set (Point 2)}
    {J : JointField 2 (GNS.space R) Label}
    {w : List (JointField.Letter 2 Label)}
variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {σ : Label} {v : List RealTest}
open QFTInfra.Foundation.Minkowski (openFutureCone)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (doubleCone)
variable {p q : Point 2}

theorem cone_core (h : IsMagneticCFTLimit ν z μ R Δ) : HasPairCore R DoubleCone.cone :=
  cone_core_of_words h (DoubleCone.Vh_words h)

theorem cone_chart (h : IsMagneticCFTLimit ν z μ R Δ) :
    WedgeChart R DoubleCone.cone (DoubleCone.Vh h) :=
  chart_of_words h (DoubleCone.Vh_words h)

theorem image_core (h : IsMagneticCFTLimit ν z μ R Δ) (hO : ConeImage O) : HasPairCore R O :=
  (cone_core h).coneImage h hO

theorem image_chart (h : IsMagneticCFTLimit ν z μ R Δ) (hO : ConeImage O) :
    ∃ U, WedgeChart R O U :=
  hO.wedgeChart h (DoubleCone.Vh_words h)

/-- The double cone is specified by its two spacetime tips. -/
theorem doubleCone_core (h : IsMagneticCFTLimit ν z μ R Δ)
    (hpq : q - p ∈ openFutureCone 2) : HasPairCore R (doubleCone p q) :=
  image_core h (ConeImage.interval hpq)

/-- Real boosts and both imaginary half turns act through the same chart. -/
theorem doubleCone_chart (h : IsMagneticCFTLimit ν z μ R Δ)
    (hpq : q - p ∈ openFutureCone 2) : ∃ U, WedgeChart R (doubleCone p q) U :=
  image_chart h (ConeImage.interval hpq)

/-- A joint word and its formal adjoint have the same sequence of local
magnetic polynomial approximants, with the adjoint taken term by term. -/
theorem paired_approximation (h : IsMagneticCFTLimit ν z μ R Δ)
    (hpq : q - p ∈ openFutureCone 2) (hJ : J.IsRegular) (hm : Magnetic J σ)
    (hw : JointField.IsLocalWord (doubleCone p q) w)
    (ha : ∀ a ∈ w, a.1 = σ ∨
      J.AffiliatedOn a.1 (doubleCone p q) (Edge.localAlg R (doubleCone p q)) ∨
      J.AffiliatedOn (J.adjoint a.1) (doubleCone p q) (Edge.localAlg R (doubleCone p q))) :
    ∃ P : ℕ → List (ℂ × List RealTest),
      (∀ n, ∀ a ∈ P n, FieldIdentity.LocalWord (doubleCone p q) a.2) ∧
      Tendsto (fun n => (magneticOp J σ (P n) J.vacuum).val) atTop (𝓝 (J.vector w)) ∧
      Tendsto (fun n => (magneticOpStar J σ (P n) J.vacuum).val) atTop
        (𝓝 (J.vector (J.starWord w))) :=
  (doubleCone_core h hpq).mixed_operator_sequence h hJ hm hw ha

/-- The same result for a magnetic polynomial adjoint prefixed to the word. -/
theorem paired_approximation_with_prefix (h : IsMagneticCFTLimit ν z μ R Δ)
    (hpq : q - p ∈ openFutureCone 2) (hJ : J.IsRegular) (hm : Magnetic J σ)
    {P : List (ℂ × List RealTest)} (hP : ∀ a ∈ P, FieldIdentity.LocalWord (doubleCone p q) a.2)
    (ha : ∀ a ∈ w, LocalSlot J (Edge.localAlg R (doubleCone p q)) a) :
    ((magneticOpStar J σ P (J.word w J.vacuum)).val,
      (J.word (J.starWord w) (magneticOp J σ P J.vacuum)).val) ∈
        (pairSpan R (doubleCone p q)).topologicalClosure :=
  (doubleCone_core h hpq).polynomial_prefix h hJ hm hP ha

/-- For the complementary algebra the word gives a point of the adjoint
graph. There is no need to identify a geometric complement with that algebra. -/
theorem doubleCone_adjoint (h : IsMagneticCFTLimit ν z μ R Δ)
    (hpq : q - p ∈ openFutureCone 2) (hΩ : J.vacuum.val = GNS.vacuum R)
    (ha : ∀ a ∈ w, LocalSlot J (Edge.localAlg R (doubleCone p q)).commutant a) :
    ∀ U, WedgeChart R (doubleCone p q) U →
      QuarterTurn.Graph R (-Real.pi) (U (J.vector w))
        (reflectionMap R (U (J.vector (J.starWord w)))) := by
  intro U hU
  have hs := cone_standard h (ConeImage.interval hpq)
  exact (hU.adjoint_iff h).mp (commutant_joint_graph hs hΩ ha)

#check @cone_core
#print axioms cone_core
#check @cone_chart
#print axioms cone_chart
#check @image_core
#print axioms image_core
#check @image_chart
#print axioms image_chart
#check @doubleCone_core
#print axioms doubleCone_core
#check @doubleCone_chart
#print axioms doubleCone_chart
#check @paired_approximation
#print axioms paired_approximation
#check @paired_approximation_with_prefix
#print axioms paired_approximation_with_prefix
#check @doubleCone_adjoint
#print axioms doubleCone_adjoint

end StressTensor.IsingIII.StarCore
end
