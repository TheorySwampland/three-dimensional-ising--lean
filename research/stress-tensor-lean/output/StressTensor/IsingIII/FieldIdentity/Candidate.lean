module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Field
public import StressTensor.IsingIII.FieldIdentity.Point.Actual
public import StressTensor.IsingIII.FieldIdentity.Detection
public import StressTensor.IsingIII.FieldIdentity.Polynomial
public import StressTensor.IsingIII.RealTime.Joint.Locality

/-! # Vacuum measurements on a joint invariant domain -/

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
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

/-- Conditions used to recover a field from its vacuum measurements.
Only inclusion of compact magnetic polynomials in the supplied
invariant domain is needed. The comparison coefficient is separate. -/
structure Candidate (J : JointField 2 (GNS.space R) Λ)
    (S : JointField.TensorLabel 2 Λ) : Prop where
  regular : J.IsRegular
  spectral : ∃ W, J.Represents W ∧ JointSpectralSupport W
  vacuum : J.vacuum.val = GNS.vacuum R
  magnetic : polynomial R Set.univ ≤ J.domain
  self : ∀ i j, J.adjoint (S i j) = S i j
  translates : ∀ a i j, J.Translates (GNS.translationUnitary R a) a (S i j)
  wedge : ∀ e b i j,
    QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.RealAffiliatedOn
      J (S i j) (Schur.region e b)
        (Edge.localAlg R (Schur.region e b))

/-- Agreement on magnetic words supplies the required inclusion without
identifying the joint domain with their span. -/
theorem magnetic_of_original (σ : Λ)
    (ho : ∀ v, LocalWord Set.univ v →
      J.vector (v.map fun f => (σ, JointField.complexify f)) = GNS.vector R v) :
    polynomial R Set.univ ≤ J.domain := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  rw [← ho v hv]
  exact (J.word _ J.vacuum).property

theorem vacuum_covariant (hr : J.IsRegular) (hv : J.vacuum.val = GNS.vacuum R) (l : Λ)
    (ht : ∀ a, J.Translates (GNS.translationUnitary R a) a l) :
    (VacuumMap.ofJoint J hr l).Covariant := by
  intro a f
  have he : GNS.translationUnitary R a J.vacuum.val = J.vacuum.val := by
    rw [hv, GNS.translationUnitary_vacuum]
  exact (ht a f (f.compSubConstCLM ℂ a) (fun _ => rfl) J.vacuum J.vacuum he).symm

variable (s : Candidate J S)

def Candidate.points : Points R :=
  fun i j => (VacuumMap.ofJoint J s.regular (S i j)).damped 1

theorem Candidate.component_spectral (i j : Fin 3) :
    (VacuumMap.ofJoint J s.regular (S i j)).Spectral := by
  obtain ⟨_, hw, hs⟩ := s.spectral
  exact VacuumMap.ofJoint_spectral s.regular hw hs _

theorem Candidate.component_covariant (i j : Fin 3) :
    (VacuumMap.ofJoint J s.regular (S i j)).Covariant :=
  vacuum_covariant s.regular s.vacuum _ (fun a => s.translates a i j)

theorem Candidate.damped_unit (i j : Fin 3) {f : RealTest}
    (hf : HasCompactSupport ⇑f) (hm : ∫ x, f x = 1) :
    Tendsto (fun r : ℝ => (timeHeat R).T 1
      (J.act (S i j) (JointField.complexify (Diamond.scaleTest 0 (Real.log r) f)) J.vacuum).val)
      (𝓝[>] 0) (𝓝 (s.points i j)) :=
  (VacuumMap.ofJoint J s.regular (S i j)).damped_unit (s.component_spectral i j)
    (s.component_covariant i j) one_pos hf hm

/-- Exterior point detections yield an identity on the original vacuum,
for every compact complex spacetime test. -/
theorem Candidate.component_vacuum (D : Source h p ha) (M : RealTime.Unit.Model μ R p)
    {c : ℂ} (hd : Detects h s.points (bT D M) c) (i j : Fin 3)
    {f : 𝓢(Point 2, ℂ)} (hf : HasCompactSupport ⇑f) :
    (J.act (S i j) f J.vacuum).val = c • D.stress M i j f (GNS.vacuum R) :=
  VacuumMap.compare_stress D M _ (s.component_spectral i j) (s.component_covariant i j)
    i j (hd.eq i j) hf

end StressTensor.IsingIII.FieldIdentity
