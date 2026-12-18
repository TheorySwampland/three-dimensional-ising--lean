module

public import StressTensor.Shear.Fusion.Strong
public import StressTensor.Shear.Fusion.Record
public import StressTensor.Native.Frame
public import StressTensor.Joint.Fusion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the sign of the fusion coefficient visible. The coefficient in
every background is fixed by the pairing of a single magnetic difference
with the native off-diagonal stress, including the polarization factor. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Fusion

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint StressTensor.Primary.Frame
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ τ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) (P : Native.Response hμ hcf.1)
    (V : Point 2 → ℝ → Ambient μ) {K : MixedKernel} {hm : Lower.Magnetic μ Δ}

/-- The coefficient in the physical two-spin fusion convention. -/
def coefficient : ℝ :=
  ((2:ℝ)^(2*Δ) *
    ⟪P.W Native.face, coordinate hcf.1 3 2 (difference (P.data V) 0 plus minus 1)⟫) /
    (2 * ‖P.W Native.face‖^2)

theorem coefficient_eq (hn : P.W Native.face ≠ 0) {c : ℝ}
    (hb : component hcf.1 3 (pairState hcf.1 (P.data V) plus minus) =
      c • P.W (StressTensor.Primary.shear plus minus)) :
    coefficient hcf P V = (2:ℝ)^(2*Δ)*2^3*c := by
  have hu : 0 < ‖P.W Native.face‖ := norm_pos_iff.mpr hn
  rw [coefficient,coordinate_apply,← pairState_eq,hb,P.W_pair,
    show (2:ℝ)^(3:ℝ) = (2:ℝ)^3 by norm_cast,smul_smul,smul_smul,
    real_inner_smul_right (P.W Native.face) (P.W Native.face),
    real_inner_self_eq_norm_sq,div_eq_iff (by positivity)]
  ring

theorem calibration (hf : PairFrame hμ hcf.1 (P.data V)) (hn : P.W Native.face ≠ 0)
    (hv : Visible hcf.1 (P.data V)) (hsim : Simple hμ hcf.1) :
    coefficient hcf P V ≠ 0 ∧
      ShellFusion (P.data V) Δ (coefficient hcf P V) ∧
      ∀ e f : Point 2, radius e = 1 → radius f = 1 → e ⬝ᵥ f = 0 →
      (2:ℝ)^(2*Δ) • coordinate hcf.1 3 2 (difference (P.data V) 0 e f 1) =
        coefficient hcf P V • P.W (StressTensor.Primary.shear e f) := by
  have hu := P.stressFrame hcf V hn
  obtain ⟨c,hc,he⟩ := frame_coefficient hcf hf hu hsim hv
  rw [coefficient_eq hcf P V hn (he plus minus plus_radius minus_radius plus_dot_minus)]
  refine ⟨mul_ne_zero (by positivity) hc,shell_fusion hcf hf hu he,?_⟩
  intro e f h₁ h₂ h₃
  rw [coordinate_apply,← pairState_eq,he e f h₁ h₂ h₃,
    show (2:ℝ)^(3:ℝ) = (2:ℝ)^3 by norm_cast,smul_smul,smul_smul]

theorem coefficient_fusion (ht : PairTest hm (P.data V) τ) (hτ : τ ≠ 0)
    (hc : Coherent (P.data V)) (hsim : Simple hμ hcf.1)
    (hn : P.W Native.face ≠ 0) (hv : Visible hcf.1 (P.data V)) (hK : Represents (P.data V) K) :
    coefficient hcf P V ≠ 0 ∧ Primary.Fusion Δ K (coefficient hcf P V) := by
  obtain ⟨hn',hf,_⟩ := calibration hcf P V (pair_frame hμ ht hτ hc) hn hv hsim
  exact ⟨hn',hf.fusion hc hK⟩

end StressTensor.Shear.Fusion
end
