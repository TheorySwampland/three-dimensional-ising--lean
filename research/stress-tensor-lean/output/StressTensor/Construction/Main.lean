module

public import StressTensor.Construction.Displacement
public import StressTensor.Native.Cut.Outer
import StressTensor.Affine.Centered
import StressTensor.Cone.Main

/-! The same physical reading fixes both signs, the one-ring coefficients
and the Ward normalization. A variance probe and a null mesh are used
only for the magnetic Hilbert space. The final limits use all meshes. -/

@[expose] public section
namespace StressTensor.Construction

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}

/-- The folded cone and magnetic irreducibility prove the required
multiplicity bound. Every other magnetic datum comes from the given
witness. The two remaining estimates are properties of the grid. -/
theorem calibrated (h : IsMagneticCFTLimit ν z μ R Δ)
    (hr : Native.Cut.MirrorLimit ν z) (hw : Displacement ν z Δ) :
    Nonempty (Calibration ν z Δ) := by
  obtain ⟨p,η,hl,hcf,V,hv⟩ := Probe.exists_probe h
  obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have he := hl.isSubsequentialScalingLimit (a := a) ⟨ha,ht⟩
  obtain ⟨β,κ,hc⟩ := Affine.centered_experiment h
  obtain ⟨Q,hu⟩ := Native.Cut.unit_of_centered h hl he hcf hc hr
  have hs := hc.separated h
  have hm := hc.similarity h
  have hd : Lower.Reads ((Q.point hcf).data V).stress :=
    Lower.Radial.experiment_reads hcf Q V h hu hm hs (hw.separated h hs)
  refine calibrate h hl hcf hv Q hd (Cone.simple he hcf h)
    (fun i => hc.mass i.polarization) hc.spatial hc.translation ?_
  intro ω hω hω' j B hp hsep
  exact Lower.Radial.experiment_coarse hcf Q V hu hm hs hc hω hω' B hp hsep

theorem realization (h : IsMagneticCFTLimit ν z μ R Δ)
    (hr : Native.Cut.MirrorLimit ν z) (hw : Displacement ν z Δ) :
    ∃! ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C := by
  obtain ⟨B⟩ := calibrated h hr hw
  exact B.realize h hw

end StressTensor.Construction
