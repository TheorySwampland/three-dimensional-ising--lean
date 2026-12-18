module

public import StressTensor.Construction.Calibration
public import StressTensor.Experiment.Similarity
public import StressTensor.Lower.Radial.Ward
public import StressTensor.Contact.Bridge
public import StressTensor.Affine.Actual
import Mathlib.Tactic.Abel

/-! Use the same uncalibrated displacement estimate twice. On a
remote pair it detects a nonzero shear. Once both lattice units are
fixed, comparison with the same grid controls every overlapping test. -/

@[expose] public section
namespace StressTensor.Construction

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (physicalBox affineCut coarse)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}

/-- All tests use the uncut, uncalibrated noise-averaged shear. The
constants for the two limiting operations are kept independent. -/
def Displacement (ν : CriticalState) (z : ℝ → NormalizationFactor) (Δ : ℝ) : Prop :=
  ∀ (o : Contact.Origin ν) (l ω δ τ θ : ℝ), Unit.Regime l ω δ τ →
    Contact.Margin o ω δ θ →
    ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ v : Fin 3 → RealTest, IsCompactFamily v →
      ∃ b, (∀ a, 0 < a → Ward.Covers (physicalBox b a) a f) ∧
        Ward.Cancellation ν z Δ b f v ∧
        Ward.Vanishes (fun h a => Ward.grid ν z f b (Ward.physical (Ward.project (strain v))) h a -
          affineCut ν z (coarse ν ω h) (Ward.project (strain v)) f 0 a)

theorem Displacement.separated (hw : Displacement ν z Δ)
    (h : IsMagneticCFTLimit ν z μ R Δ) (hs : Lower.Radial.OnSeparated ν z) :
    Lower.Radial.SeparatedWard μ (Experiment.reading ν z) := by
  obtain ⟨o⟩ := Contact.Origin.exists_origin ν
  obtain ⟨l,ω,τ,θ,hr,hm,_⟩ := Contact.exists_regime o one_pos one_pos one_pos
  exact Lower.Radial.separated_ward_zero (Δ := Δ) h.1 hs hr.cutoff_pos hr.cutoff_lt_one
    fun hp hv => hw o l ω 1 τ θ hr hm 2 _ hp.compact _ hv.compact

namespace Calibration

variable (B : Calibration ν z Δ)

theorem agreement (h : IsMagneticCFTLimit ν z μ R Δ) :
    Contact.CoarseAgreement ν z B.ℓ B.ω :=
  B.profile.two_scale h B.signed B.margin B.scalar (fun j => Affine.fixed_tail ν j.polarization)

theorem balance (h : IsMagneticCFTLimit ν z μ R Δ) (hw : Displacement ν z Δ) :
    Ward.IsLatticeBalance ν z Δ B.ℓ := by
  intro m f hf v hv
  obtain ⟨b,hb,hc,hs⟩ := hw B.origin _ _ _ _ _ B.profile.regime B.margin m f hf v hv
  have ha : Ward.Vanishes (fun h a =>
      smearedMoment ν z B.ℓ a (Ward.project (strain v)) f -
      affineCut ν z (coarse ν B.ω h) (Ward.project (strain v)) f 0 a) :=
    Ward.vanishes_iff.mpr ((B.agreement h).tensor hf
      (Ward.project_test (Ward.strain_test hv)) (Ward.project_trace _))
  have ht := (B.agreement h).ward _ _ hf _
    (Ward.project_test (Ward.strain_test hv)) (Ward.project_trace (strain v))
  apply hc.balance hb ht
  apply Ward.Vanishes.congr ((hs.sub ha).add ht)
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by abel

include B in
theorem realize (h : IsMagneticCFTLimit ν z μ R Δ) (hw : Displacement ν z Δ) :
    ∃! r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ r T C :=
  fixed h B.signed.moving B.signed.prediction (B.balance h hw) B.nonzero B.fusion

end Calibration
end StressTensor.Construction
