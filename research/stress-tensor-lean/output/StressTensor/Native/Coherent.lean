module

public import StressTensor.Native.Local
public import StressTensor.Joint.Probe
import Mathlib.Tactic.Linarith

/-! Coherence of native point readings follows from the magnetic
realization and separation estimates alone. In particular the magnetic
pair can test the native response before any stress calibration. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

open UniqueCFT.Coupling (shiftLp)
open Joint Shear Metric

namespace Response

variable {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) (P : Response hμ hcf.1)
    {V : Point 2 → ℝ → Ambient μ} {z : ℝ → NormalizationFactor}
    (hl : IsFullScalingLimit ν p μ)

include hl

theorem stress_capped (V : Point 2 → ℝ → Ambient μ)
    (x : Point 2) {t : ℝ} (ht : 0 < t) (A : Tensor) :
    Capped (μ := μ) ((P.data V).stress x t A) := by
  obtain ⟨C, _, hC⟩ := separated_projection hl x ht
  have hm : 0 < 2 * (t / 4) := by linarith
  have hb : 2 * (t / 4) ≤ t := by linarith
  rw [P.stress_smaller V hcf x hm hb]
  exact ⟨_, hC _ (profile_mem hμ hcf.1 (P.W A) hm)⟩

theorem stress_law (V : Point 2 → ℝ → Ambient μ) (x : Point 2) (A : Tensor) :
    ShellLaw x (fun t => (P.data V).stress x t A) := by
  refine ⟨fun _ ht => P.stress_capped hcf hl V x ht A, ?_, ?_⟩
  · intro r t hr ht
    exact localSpace_mono μ (ball_subset_ball ht.le) (P.stress_local hcf V x hr A)
  intro r t hr ht
  exact P.stress_tower V hcf x hr ht.le A

theorem coherent (hv : MagneticFamily ν p μ z V) : Coherent (P.data V) :=
  fun x => ⟨P.stress_law hcf hl V x, hv.law hl hcf.1 x⟩

end Response
end StressTensor.Native
end
