module

public import StressTensor.IsingIII.MagneticFlow.Extension.Sum
public import StressTensor.IsingIII.MagneticFlow.Extension.Region
public import StressTensor.IsingIII.RealTime.Joint.Magnetic

/-! # Stress identities on the entire physical joint extension -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (ExtendsStress Label stressLabel)
open FieldIdentity (LocalWord)
open StarCore (Magnetic magneticWord)
open WardCharge.Observable.Local (Paired)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)
    {Λ : Type*} {Y : JointField 2 (GNS.space R) Λ}
    {σ : Λ} {τ : JointField.TensorLabel 2 Λ} {V : JointDistribution 2 Λ}
    (hY : ExtendsStress (D.joint M) Y σ τ V)

include hY

theorem extension_magnetic : Magnetic Y σ :=
  StarCore.magnetic_iff_scalar.mpr
    ⟨hY.scalar, fun v => (hY.magnetic v).trans (D.scalar_original M v)⟩

/-- The arbitrary joint extension inherits the full distributional
stress identities on its own invariant domain. -/
theorem extension_conserved : Y.ConservedTensor τ :=
  conserved_of_extension hY (D.scalar_cyclic M) (D.joint_conservation M)

/-- Against a magnetic word the insertion is determined by the original
stress, including inputs of the extension outside the smooth domain. -/
theorem extension_pair (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (v : List RealTest) (x : Y.domain) :
    ⟪GNS.vector R v, (Y.act (τ i j) f x).val⟫_ℂ =
      ⟪D.stress M i j (JointField.conjugate f) (GNS.vector R v), x.val⟫_ℂ := by
  have hp := act_pair hY.regular (τ i j) f (Y.word (magneticWord σ v) Y.vacuum) x
  rw [hY.tensor, extension_word hY] at hp
  have h₁ := (extension_magnetic D M hY).2 v
  have h₂ := (D.scalar_magnetic M).2 v
  change (Y.word (magneticWord σ v) Y.vacuum).val = _ at h₁
  change ((D.joint M).word (magneticWord none v) (D.joint M).vacuum).val = _ at h₂
  rw [h₁, stressLabel, D.joint_stress, h₂] at hp
  exact hp

/-- Equality of actions on the intersection, with no assumption
that either domain is contained in the other. -/
theorem extension_stress (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (x : Y.domain)
    (hx : RealTime.Smooth R x.val) :
    (Y.act (τ i j) f x).val = D.stress M i j f x.val := by
  apply (GNS.family R).eq_of_vector_inner
  intro v
  change ⟪GNS.vector R v, (Y.act (τ i j) f x).val⟫_ℂ = _
  rw [extension_pair D M hY]
  have hp := act_pair (D.joint_regular M) (stressLabel i j) f
    ((D.joint M).word (magneticWord none v) (D.joint M).vacuum) ⟨x.val,hx⟩
  have h₂ := (D.scalar_magnetic M).2 v
  change ((D.joint M).word (magneticWord none v) (D.joint M).vacuum).val = _ at h₂
  change ⟪_, D.stress M i j f x.val⟫_ℂ =
    ⟪D.stress M i j (JointField.conjugate f)
      ((D.joint M).word (magneticWord none v) (D.joint M).vacuum).val, x.val⟫_ℂ at hp
  rw [h₂] at hp
  exact hp.symm

end StressTensor.IsingIII.MagneticFlow
