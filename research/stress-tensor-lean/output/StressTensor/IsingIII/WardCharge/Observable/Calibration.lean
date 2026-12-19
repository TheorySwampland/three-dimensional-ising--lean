module

public import StressTensor.IsingIII.WardCharge.Observable.Scale
public import StressTensor.IsingIII.OPE.Bound
public import StressTensor.Probe.Law
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import StressTensor.IsingIII.Moving.Identity
import StressTensor.Construction.Main
import StressTensor.Native.Rational.Limit.Main
import StressTensor.Ward.Response
import StressTensor.Sign.Main
import StressTensor.Sign.Positive
import StressTensor.Affine.Centered
import StressTensor.Cone.Main

/-! A native shell for the given stress insertion. Identification of the
two lattice units makes the varying-unit limit available for the full
smeared functional, including magnetic windows with common support. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- Retain a moving-site realization, its localization and its bounds
together with the physical smeared limit at the same varying units. -/
structure CalibratedShell (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (T : StressInsertion) where
  p : NormalizationTest
  a : ℕ → ℝ
  L : ℝ → ℝ × ℝ
  D : Joint.ShellData (Probe.law μ p)
  tangent : IsSubsequentialScalingLimit ν p a (Probe.law μ p)
  stressAt : Joint.StressAt ν p (Probe.law μ p) L D.stress
  smeared : Unit.SmearedScaleLimit ν z L T
  coherent : Joint.Coherent D
  bound : OPE.ShellBound D
  translate : ∀ x ρ A,
    D.stress x ρ A = UniqueCFT.Coupling.shiftLp tangent x (D.stress 0 ρ A)

/-- The shell and its calibration are obtained before selecting the
magnetic observations, the region or the tensor window. -/
theorem exists_calibrated_shell (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    Nonempty (CalibratedShell ν z μ T) := by
  have hw : Construction.Displacement ν z Δ := Ward.displacement h
  obtain ⟨p,η,hl,hcf,V,hv⟩ := Probe.exists_probe h
  obtain rfl := Probe.unique h p hl
  obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hη := hl.isSubsequentialScalingLimit (a := a) ⟨ha,ht⟩
  obtain ⟨β,κ,hx⟩ := Affine.centered_experiment h
  obtain ⟨Q,hu⟩ := Native.Cut.unit_of_centered h hl hη hcf hx (Native.Rational.Limit.mirrors h)
  have hs := hx.separated h
  have hm := hx.similarity h
  have hr : Lower.Reads ((Q.point hcf).data V).stress :=
    Lower.Radial.experiment_reads hcf Q V h hu hm hs (hw.separated h hs)
  obtain ⟨L,c,δ,hc,hδ,_,hd,hfu,hfit,hafter⟩ :=
    Construction.from_shape h hl hcf hv Q hr (Cone.simple hη hcf h)
  obtain ⟨o⟩ := Contact.Origin.exists_origin ν
  obtain ⟨l,ω,τ,θ,hreg,hmargin,hgap,h₁,h₂⟩ :=
    Contact.exists_regime o hδ hx.translation hx.spatial
  have hp := Construction.observations h hl hcf (Q.point hcf) hd hr hfit hreg
    hx.spatial hx.translation h₁.le h₂.le (fun i => hx.mass i.polarization)
    (fun _ => Lower.Radial.experiment_coarse hcf Q V hu hm hs hx hreg.cutoff_pos hreg.cutoff_lt_one)
  obtain ⟨K,_,hk⟩ := hd.exists_kernel hl
  obtain ⟨r,hunit⟩ := Unit.calibrated_signed h.1 hl hd hk (Affine.profile_covariant ν l ω)
    (hp.signed .bond) (hp.signed .face)
  rw [min_self] at hunit
  let B : Construction.Calibration ν z Δ :=
    ⟨r,K,L,l,ω,δ,τ,θ,c,o,hmargin,hgap,hp,hunit,hafter hk hunit,hc,hd.fusion hl hcf.1 hk hfu⟩
  obtain ⟨_,_,hU⟩ := signed_realization h B.signed.moving B.signed.prediction
    (B.balance h hw) B.nonzero B.fusion
  have he : r = ℓ := (Moving.identity_of_stress h (Sign.positive_of_stress h hU) hℓ hU hT).1
  have hsmeared := varying_smeared hT.smearedLimit ⟨hℓ.1.ne', hℓ.2.ne'⟩
    (show Tendsto L atTop (𝓝 ℓ) by rw [← he]; exact hunit.scale)
  exact ⟨⟨p,a,L,(Q.point hcf).data V,hη,fun w x u hu ρ hρ => (hd w x u hu ρ hρ).1,
    hsmeared, hd.coherent hl hcf.1, OPE.shell_bound hl hcf (Q.point hcf) hv,
    (Q.point hcf).stress_shift V⟩⟩

end StressTensor.IsingIII.WardCharge.Observable
end
