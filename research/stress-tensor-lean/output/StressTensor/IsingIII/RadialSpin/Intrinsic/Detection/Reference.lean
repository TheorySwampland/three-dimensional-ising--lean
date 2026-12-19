module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Detection.Stress

/-! The actual damped stress column is independent of the two choices
used to construct a radial realization. Its fixed shear component is
nonzero on the same open family used for all the other tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.OPE.Buffered
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z η R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

variable (D : RealTime.Source h p ha) (M : RealTime.Unit.Model η R p)

theorem stress_points_eq {p' : NormalizationTest} {a' : ℕ → ℝ} {ha' : IsVanishingMesh a'}
    (D' : RealTime.Source h p' ha') (M' : RealTime.Unit.Model η R p') :
    RealTime.bT D M = RealTime.bT D' M' := by
  obtain ⟨_, _, _, _, ℓ, h₁, h₂, T, C, _, hT, _⟩ := exists_realized_multiplet h p ha
  have hd : FieldIdentity.Detects h (RealTime.bT D M) (RealTime.bT D' M') 1 := by
    intro i j n Y hY
    rw [one_mul, RealTime.Detection.Single.bT_vector D M ⟨h₁, h₂⟩ hT n Y
      (box_strictMono hY) (box_time hY), RealTime.Detection.Single.bT_vector D' M' ⟨h₁, h₂⟩
        hT n Y (box_strictMono hY) (box_time hY)]
  funext i j
  exact (hd.eq i j).trans (one_smul ℂ _)

theorem stress_shear_reading :
    ∃ n, ∃ Y ∈ box n,
      ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0),
        RealTime.bT D M 0 1⟫_ℂ ≠ 0 := by
  by_contra! hz
  apply D.tensor.face_ne_zero D.nonzero
  apply embed.injective
  rw [map_zero]
  apply detect (outer h p ha) (total h p ha)
  rintro ⟨n, Y, hY⟩
  rw [inner_zero_right]
  refine (reads_stress h p ha D M n Y hY 0 1).trans ?_
  exact (congrArg (conj (RealTime.phase 0 1) * ·) (hz n Y hY)).trans (mul_zero _)

theorem stress_shear_ne : RealTime.bT D M 0 1 ≠ 0 := by
  obtain ⟨n, Y, _, hn⟩ := stress_shear_reading D M
  intro he
  exact hn (by rw [he, inner_zero_right])

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
