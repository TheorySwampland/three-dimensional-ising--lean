module

public import StressTensor.IsingIII.RadialSpin.Pairing
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import StressTensor.Native.Main
import StressTensor.Native.Rational.Limit.Main
import StressTensor.Ward.Response
import StressTensor.Construction.Displacement
import StressTensor.Lower.Main
import StressTensor.Cone.Main
import StressTensor.Sign.Positive

/-! Carry the shell representation through calibration on a prescribed
magnetic sphere. Uniqueness of the lattice units then identifies the
separated kernel of every realization with the same shell moments. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

/-- Construct a positive realization together with its nonzero tensor.
The kernel retained from the joint limit is the one entering the Ward law. -/
theorem exists_realized_multiplet :
    ∃ W : Tensor →ₗ[ℝ] Space (Probe.law η p), W ≠ 0 ∧
      Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W ∧
      Joint.Coherent (data h p ha W) ∧
      ∃ ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧ ∃ (T : StressInsertion) (C : ℝ),
        0 < C ∧ IsStressEnergyTensor ν z η Δ ℓ T C ∧ Joint.Represents (data h p ha W) T.kernel := by
  have hl := Probe.full h p
  have hcf := Probe.conformal h p
  let V := Probe.representative h p
  obtain ⟨Q, hQ⟩ := Native.probe_unit_pair h p ha (Native.Rational.Limit.mirrors h)
  let P := Q.point hcf
  obtain ⟨β, κ, hc⟩ := Affine.centered_experiment h
  have hs := hc.separated h
  have hm := hc.similarity h
  have hw : Construction.Displacement ν z Δ := Ward.displacement h
  have hr : Lower.Reads (P.data V).stress :=
    Lower.Radial.experiment_reads hcf Q V h hQ hm hs (hw.separated h hs)
  have hn : P.W ≠ 0 := fun hz =>
    (Lower.direction_of_reads hcf P V hr).nonzero (DFunLike.congr_fun hz Native.face)
  obtain ⟨L, c, δ, hne, hδ, _, hd, hfu, hf, hafter⟩ :=
    Construction.from_shape h hl hcf (Probe.representative_family h p) Q hr
      (Cone.simple_on_probe h p ha)
  have hcoh := hd.coherent hl hcf.1
  refine ⟨P.W, hn, ⟨P.W_symmetric, Q.point_traceless hcf, P.W_even, P.W_mirror, P.W_mode hcf⟩,
    hcoh, ?_⟩
  obtain ⟨o⟩ := Contact.Origin.exists_origin ν
  obtain ⟨l, ω, τ, θ, hreg, hmargin, hgap, ht, ht'⟩ :=
    Contact.exists_regime o hδ hc.translation hc.spatial
  have hmeasure : Construction.Measures ν z η p (P.data V).stress β κ ω :=
    fun _ B hp hsep => Lower.Radial.experiment_coarse hcf Q V hQ hm hs hc
      hreg.cutoff_pos hreg.cutoff_lt_one B hp hsep
  have hp := Construction.observations h hl hcf P hd hr hf hreg hc.spatial hc.translation
    ht.le ht'.le (fun j => hc.mass j.polarization) hmeasure
  obtain ⟨K, _, hK⟩ := hd.exists_kernel hl
  obtain ⟨ℓ, hu⟩ := Unit.calibrated_signed h.1 hl hd hK (Affine.profile_covariant ν l ω)
    (hp.signed .bond) (hp.signed .face)
  rw [min_self] at hu
  let B : Construction.Calibration ν z Δ :=
    ⟨ℓ, K, L, l, ω, δ, τ, θ, c, o, hmargin, hgap, hp, hu, hafter hK hu, hne,
      hfu.fusion hcoh hK⟩
  obtain ⟨C, hC, hT⟩ := signed_realization h hu.moving hu.prediction
    (B.balance h hw) hne B.fusion
  obtain ⟨h₁, h₂⟩ := Sign.positive_of_stress h hT
  exact ⟨ℓ, h₁, h₂, Agreement.insertion K, C, hC, hT, hK⟩

/-- A single radial tensor represents all positive calibrations of the
given magnetic witness, simultaneously in every separated configuration. -/
theorem exists_common_multiplet :
    ∃ W : Tensor →ₗ[ℝ] Space (Probe.law η p), W ≠ 0 ∧
      Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W ∧
      Joint.Coherent (data h p ha W) ∧
      ∀ {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}, (0 < ℓ.1 ∧ 0 < ℓ.2) →
        IsStressEnergyTensor ν z η Δ ℓ T C → Joint.Represents (data h p ha W) T.kernel := by
  obtain ⟨W, hn, hW, hc, r, h₁, h₂, U, D, _, hU, hK⟩ := exists_realized_multiplet h p ha
  refine ⟨W, hn, hW, hc, ?_⟩
  intro ℓ T C hℓ hT
  obtain rfl := unique_calibration h hℓ ⟨h₁, h₂⟩ hT hU
  intro k m x y hs A ρ hρ ha'
  exact (kernel_eq hT.separatedLimit hU.separatedLimit hs A).trans (hK k m x y hs A ρ hρ ha')

end StressTensor.IsingIII.RadialSpin
