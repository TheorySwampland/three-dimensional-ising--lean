module

public import StressTensor.Unit.Representative
public import StressTensor.Unit.Retention
public import StressTensor.Unit.Calibration
public import StressTensor.Mirror.Cell
import Mathlib.Tactic.Ring

/-! A nonzero affine response yields the native self-pair, and a
two-sided estimate of the *raw* lattice shell norms once the units have
been fixed. The trace of the initial response is immaterial. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial (Ambient axis axis_self)
open StressTensor.Mirror (forecast)
open StressTensor.Measurement (symmetricProbe)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ c τ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    {P : Native.Response hμ hs} {V : Point 2 → ℝ → Ambient μ}
    {L : ℝ → ℝ × ℝ} {ℓ : ℝ × ℝ} {K : MixedKernel} {z : ℝ → NormalizationFactor}
    {F : Tensor → Cell} {D : Joint.ShellData μ}

theorem Channel.face_image (P : Native.Response hμ hs) :
    P.W Channel.face.polarization = P.W Native.face := by
  have h : Channel.face.polarization =
      (1/2 : ℝ) • (Native.face + Native.face.transpose) := by
    rw [Native.face, Matrix.transpose_single]
    rfl
  rw [h, map_smul, map_add, P.W_symmetric, ← two_smul ℝ, one_div, inv_smul_smul₀ two_ne_zero]

theorem Channel.native_pair (j : Channel) (hcf : IsConformalField μ Δ)
    {Q : Native.Response hμ hcf.1} (hn : Q.W Native.face ≠ 0)
    (hr : Joint.Represents (Q.data V) K) : j.PairLaw K := by
  have hy : axis 2 ≠ 0 := by
    intro hz
    have ht := axis_self 2
    rw [hz] at ht
    exact zero_ne_one ht
  have he : Q.W j.polarization = Q.W Native.face ∨ Q.W j.polarization = Q.W Native.axial := by
    cases j
    · exact Or.inr rfl
    exact Or.inl (face_image Q)
  have hu : Q.W j.polarization ≠ 0 := by
    rcases he with h | h
    · exact h.trans_ne hn
    rw [h, Q.W_axial]
    exact smul_ne_zero two_ne_zero (map_ne_zero_iff _ (UniqueCFT.Radial.reflect hμ _).injective
      |>.mpr hn)
  exact j.pairLaw_of_inner hr hy (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)) fun _ _ _ hρ hlt =>
    Q.stress_remote hcf V he hρ hρ hlt.le

theorem Channel.fixed_norm (j : Channel)
    (h : CalibratedSigned ν z L K F τ ℓ) (hf : IsFullScalingLimit ν p μ)
    (hu : Joint.Strong ν p μ z L D) :
    Tendsto (fun t : ℝ => t^3 * ‖forecast ν j.support t‖) atTop
      (𝓝 (‖D.stress 0 1 j.polarization‖ * |j.amount ℓ|)) := by
  have ht : Tendsto (fun t => j.amount (L t)) atTop (𝓝 (j.amount ℓ)) := by
    cases j
    · exact h.scale.fst_nhds
    exact h.scale.snd_nhds
  have hn : j.amount ℓ ≠ 0 := by
    cases j
    · exact h.nonzero.1
    exact h.nonzero.2
  refine ((j.forecast_limit hu hf zero_lt_one).mul ht.abs).congr' ?_
  filter_upwards [ht.eventually_ne hn] with t he
  rw [one_mul, div_mul_cancel₀ _ (abs_ne_zero.mpr he)]

theorem Channel.fixed_lower (j : Channel)
    (h : CalibratedSigned ν z L K F τ ℓ) (hf : IsFullScalingLimit ν p μ)
    (hu : Joint.Strong ν p μ z L D) (hr : Joint.Represents D K)
    (hp : j.PairLaw K) :
    ∃ d > (0 : ℝ), ∀ᶠ t : ℝ in atTop, d ≤ t^3 * ‖forecast ν j.support t‖ := by
  have hn : j.amount ℓ ≠ 0 := by
    cases j
    · exact h.nonzero.1
    exact h.nonzero.2
  have hb := mul_pos (j.pair_positive hu hf hr hp) (abs_pos.mpr hn)
  exact ⟨_,half_pos hb,(j.fixed_norm h hf hu).eventually_const_le (half_lt_self hb)⟩

theorem native_strong (hcf : IsConformalField μ Δ) {Q : Native.Response hμ hcf.1}
    (hsim : Shear.Simple hμ hcf.1) (hn : Q.W Native.face ≠ 0)
    (hf : IsFullScalingLimit ν p μ) (hv : Joint.MagneticFamily ν p μ z V)
    (hfu : Joint.ShellFusion (Q.data V) Δ c) (hc : c ≠ 0) :
    ∃ L : ℝ → ℝ × ℝ, (∀ᶠ R in atTop, (L R).1 ≠ 0 ∧ (L R).2 ≠ 0) ∧
      Joint.Strong ν p μ z L (Q.traceless.data V) := by
  obtain ⟨L,hL,hd,hf⟩ := Mirror.exists_scales hcf hsim hn hf hv hfu hc
  exact ⟨L,hL,strong_traceless Q hv hd hf⟩

end StressTensor.Unit
end
