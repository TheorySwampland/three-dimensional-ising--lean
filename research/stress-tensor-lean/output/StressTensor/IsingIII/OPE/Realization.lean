module

public import StressTensor.IsingIII.OPE.Bound
public import StressTensor.IsingIII.OPE.Sphere
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair.Definition
import StressTensor.IsingIII.Moving.Identity
import StressTensor.Construction.Main
import StressTensor.Native.Rational.Limit.Main
import StressTensor.Ward.Response
import StressTensor.Sign.Main
import StressTensor.Sign.Positive
import StressTensor.Affine.Centered
import StressTensor.Cone.Main

/-! Keep the exterior representatives when fixing both lattice units.
The identification of stresses transfers only their separated readings.
No property of the kernel at colliding points is required. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Joint
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- The shell supplying the stress limit also controls the error for
every ordered orthogonal frame, before the background is specified. -/
structure ExteriorRepresentation (D : ShellData η) (Δ c : ℝ) (K : MixedKernel) : Prop where
  coherent : Coherent D
  represents : Represents D K
  bound : ShellBound D
  error : ∀ ρ : ℝ, 0 < ρ → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p e f : Point 2, radius e = 1 → radius f = 1 →
      e ⬝ᵥ f = 0 → ‖shellError D Δ c ρ p e f s‖ < ε

/-- Retain the native shell data at the point where the calibration
would ordinarily be packaged with just its scalar fusion law. -/
private theorem calibration_with_shell (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃ (B : Construction.Calibration ν z Δ) (η : FieldLaw) (D : ShellData η),
      ExteriorRepresentation D Δ B.c B.K := by
  have hw : Construction.Displacement ν z Δ := Ward.displacement h
  obtain ⟨p,η,hl,hcf,V,hv⟩ := Probe.exists_probe h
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
  refine ⟨⟨r,K,L,l,ω,δ,τ,θ,c,o,hmargin,hgap,hp,hunit,hafter hk hunit,hc,
    hd.fusion hl hcf.1 hk hfu⟩, η, (Q.point hcf).data V, hd.coherent hl hcf.1,
    hk, shell_bound hl hcf (Q.point hcf) hv, ?_⟩
  intro ρ hρ ε hε
  exact eventually_shellError_lt hcf
    (Shear.Fusion.family_frame hη hcf h hl hv (Probe.of_full h p hl).2) hfu hρ hε

/-- Any admissible stress has a representation with uniform bounds and
the physical coefficient, using only the original magnetic witness. -/
theorem exterior_of_stress (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (η : FieldLaw) (D : ShellData η),
      ExteriorRepresentation D Δ (-(3 * Δ) / (Real.pi * C)) T.kernel := by
  obtain ⟨B,η,D,hd⟩ := calibration_with_shell h
  obtain ⟨d,hpos,hU⟩ := signed_realization h B.signed.moving B.signed.prediction
    (B.balance h (Ward.displacement h)) B.nonzero B.fusion
  obtain ⟨_,hcoeff,hK⟩ := Moving.identity_of_stress h (Sign.positive_of_stress h hU) hℓ hU hT
  subst d
  have hc : -(3 * Δ) / (Real.pi * C) = B.c := by
    rw [← div_div, div_eq_iff hpos.ne']
    exact (Sign.coefficient B.fusion hU.magneticThreePoint hU.stressTwoPoint).symm
  rw [hc]
  refine ⟨η,D,hd.coherent,?_,hd.bound,hd.error⟩
  intro k m x y hs A ρ hρ ha
  exact (hK x y hs A).symm.trans (hd.represents k m x y hs A ρ hρ ha)

end StressTensor.IsingIII.OPE
