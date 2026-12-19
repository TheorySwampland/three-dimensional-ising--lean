module

public import StressTensor.IsingIII.OPE.Buffered.Reading
public import StressTensor.IsingIII.RealTime.Source
import StressTensor.IsingIII.RealTime.Chain.Heat
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Continuity
import StressTensor.IsingIII.OPE.Bound
import Mathlib.Tactic.Positivity

/-! Strong continuity of the unprojected magnetic pair at fixed positive
separation. The shell bound is uniform in the center of each insertion. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (IsMagneticCFTLimit)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha)

/-- Vary the center and the direction simultaneously, with no norm
restriction on the direction. -/
theorem magneticPair_joint {r : ℝ} (hr : 0 < r) :
    Continuous (fun u : Point 2 × Point 2 => magneticPair D.data Δ u.1 u.2 r) := by
  have hρ : 0 < r / 2 / 16 := by positivity
  have hc := RealTime.Chain.magnetic_shell_continuous h p ha hρ
  obtain ⟨B,hB⟩ := magnetic_bound (Probe.full h p) (Probe.representative_family h p) hρ
  have hv : Continuous (fun u : Point 2 × Point 2 => (r / 2) • u.2) :=
    (continuous_snd : Continuous (@Prod.snd (Point 2) (Point 2))).const_smul (r / 2)
  have hp := RadialSpin.Odd.packet_continuous (μ := Probe.law μ p) (C := B)
    (hc.comp (continuous_fst.add hv)) (fun u => hB (u.1 + (r / 2) • u.2))
    (hc.comp (continuous_fst.sub hv))
  exact hp.const_smul (r ^ (2 * Δ))

theorem magneticPair_continuous (x : Point 2) {r : ℝ} (hr : 0 < r) :
    Continuous (fun e : Point 2 => magneticPair D.data Δ x e r) :=
  (magneticPair_joint D hr).comp (f := fun e : Point 2 => (x,e))
    (continuous_const.prodMk continuous_id)

end StressTensor.IsingIII.OPE.Buffered
