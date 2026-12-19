module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Detection.Basic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Read
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Identify.Main
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Total.Main
public import StressTensor.IsingIII.RealTime.Detection.Single.Vector
import StressTensor.IsingIII.RealTime.Candidate.Basic

/-! The physical stress column is detected by its actual calibrated
magnetic tensor. A proportionality on the sphere is equivalent to the
same proportionality of all damped point measurements. -/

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
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

variable (D : RealTime.Source h p ha) (M : RealTime.Unit.Model η R p)

/-- Undoing the Wick multiplier gives the same exterior readings in the
two spaces. Positive calibration is obtained from the model. -/
theorem reads_stress :
    Reads h p ha (observation h (RealTime.bT D M))
      (fun i j => embed (D.W (Matrix.single i j 1))) := by
  obtain ⟨_, _, _, _, ℓ, h₁, h₂, T, C, _, hT, _⟩ := exists_realized_multiplet h p ha
  intro n Y hY i j
  change ⟪embed (exterior h p ha Y), embed (D.W (Matrix.single i j 1))⟫_ℂ =
    observation h (RealTime.bT D M) i j Y
  rw [observation_apply, RealTime.Detection.Single.bT_vector D M ⟨h₁, h₂⟩ hT n Y
    (box_strictMono hY) (box_time hY), ← mul_assoc, ← RealTime.Candidate.b_conj_phase,
    RealTime.Candidate.b_phase, one_mul, embed_inner,
    exterior_stress h p ha D.tensor D.coherent (D.represents ⟨h₁, h₂⟩ hT)
      (box_injective hY) (box_radius hY)]

theorem detects_iff_radial {b : FieldIdentity.Points R}
    {w : Fin 3 → Fin 3 → Sphere (Probe.law η p)} (hr : Reads h p ha (observation h b) w)
    (c : ℂ) :
    FieldIdentity.Detects h b (RealTime.bT D M) c ↔
      ∀ i j, w i j = c • embed (D.W (Matrix.single i j 1)) := by
  rw [detects_iff_observation]
  have ht := reads_stress h p ha D M
  constructor
  · intro he i j
    apply detect (outer h p ha) (total h p ha)
    rintro ⟨n, Y, hY⟩
    exact (hr n Y hY i j).trans ((he n Y hY i j).trans
      ((congrArg (c * ·) (ht n Y hY i j).symm).trans
        (inner_smul_right (embed (exterior h p ha Y)) (embed (D.W (Matrix.single i j 1))) c).symm))
  intro hw n Y hY i j
  refine (hr n Y hY i j).symm.trans ?_
  rw [hw]
  exact (inner_smul_right (embed (exterior h p ha Y)) (embed (D.W (Matrix.single i j 1))) c).trans
    (congrArg (c * ·) (ht n Y hY i j))

/-- The coefficient is unique even when the given column is zero. -/
theorem detects_of_reads {b : FieldIdentity.Points R}
    {w : Fin 3 → Fin 3 → Sphere (Probe.law η p)} (hr : Reads h p ha (observation h b) w)
    (he : ∀ i j, Energy (Probe.scale h p) 3 (w i j)) (hf : ScalarLaw box (observation h b)) :
    ∃! c : ℂ, FieldIdentity.Detects h b (RealTime.bT D M) c := by
  obtain ⟨h₁,h₂⟩ := Reads.conserved h p ha hr he (total h p ha) hf
  obtain ⟨c, hc, hu⟩ := complex_proportional h p ha D.tensor D.nonzero w h₁ h₂
  exact ⟨c, (detects_iff_radial h p ha D M hr c).mpr hc, fun d hd =>
    hu d ((detects_iff_radial h p ha D M hr d).mp hd)⟩

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
