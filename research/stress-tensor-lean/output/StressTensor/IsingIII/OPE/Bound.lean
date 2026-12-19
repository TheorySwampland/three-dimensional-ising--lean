module

public import StressTensor.Joint.Fusion.Pair
public import StressTensor.Native.Coherent
import StressTensor.KernelScale.Translate
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! A cap on a fixed shell can be chosen independently of its center.
Magnetic forecasts translate on the lattice. Native stress representatives
translate on the field law and depend linearly on the polarization. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing UniqueCFT.Coupling
open UniqueCFT.Radial (Ambient shift_ae move)
open UniqueCFT.Transfer (shell mem_shell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open Joint
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {Δ ρ : ℝ}
    {V : Point 2 → ℝ → Ambient μ} {hμ : IsSubsequentialScalingLimit ν p a μ}

/-- Uniformity concerns the numerical bound. The null set may depend on
the center, the polarization and the species of insertion. -/
def ShellBound (D : ShellData μ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ S : Set Tensor, IsCompact S → ∃ B : ℝ, 0 ≤ B ∧
    (∀ x : Point 2, ∀ A ∈ S, ∀ᵐ φ ∂μ.toMeasure, |D.stress x ρ A φ| ≤ B) ∧
    (∀ x : Point 2, ∀ᵐ φ ∂μ.toMeasure, |D.magnetic x ρ φ| ≤ B)

private theorem magnetic_translate (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (t : ℝ) (n : ℕ) (o : Site) :
    forecast ν n o (magnetic z t o) = shiftReading o (forecast ν n 0 (magnetic z t 0)) := by
  have hs : translate o (stencil 0) = stencil o := by
    ext i
    rw [mem_translate, mem_stencil, mem_stencil, sub_zero]
  have hr : translate o (shell 0 n) = shell o n := by
    ext i
    rw [mem_translate, mem_shell, mem_shell, sub_zero]
  have hm : shiftReading o (magnetic z t 0) = magnetic z t o := by
    funext σ
    simp only [shiftReading, magnetic, spinValue, zero_add]
  rw [forecast, forecast, KernelScale.shift_recordPrediction ν o _ (magnetic_local z t 0),
    hs, hr, hm]

theorem magnetic_bound (hl : IsFullScalingLimit ν p μ)
    (hv : MagneticFamily ν p μ z V) (hρ : 0 < ρ) :
    ∃ B : ℝ, ∀ x : Point 2, ∀ᵐ φ ∂μ.toMeasure, |V x ρ φ| ≤ B := by
  obtain ⟨b,⟨w⟩⟩ := Joint.exists_sample (ν := ν) hl
  have hz : Tendsto (fun j => latticePoint (b j) 0) atTop (𝓝 (0 : Point 2)) := by
    have he (t : ℝ) : latticePoint t 0 = 0 := by ext i; simp [latticePoint]
    simp only [he, tendsto_const_nhds]
  obtain ⟨B,hB⟩ := forecast_cap w (fun j => magnetic_local z (b j) 0)
    (v := V 0) (fun s hs => (hv 0 s hs).2 w _ hz) hρ
  refine ⟨B, fun x => ?_⟩
  have ht := forecast_convergence w (fun j => magnetic_local z (b j) (roundSite (b j) x))
    ((hv x ρ hρ).2 w _ (round_tendsto w x))
  have hb : ∀ᵐ ω ∂law μ, |V x ρ ω.1| ≤ B := by
    refine cap_limit ht ?_
    filter_upwards [hB] with j hj ω
    rw [magnetic_translate]
    exact hj _
  unfold law at hb
  filter_upwards [Measure.ae_ae_of_ae_prod hb] with φ hφ
  obtain ⟨_,h⟩ := hφ.exists
  exact h

theorem stress_bound (hl : IsFullScalingLimit ν p μ) (hcf : IsConformalField μ Δ)
    (P : Native.Response hμ hcf.1) (V : Point 2 → ℝ → Ambient μ) (hρ : 0 < ρ)
    {S : Set Tensor} (hS : IsCompact S) :
    ∃ B : ℝ, ∀ x : Point 2, ∀ A ∈ S, ∀ᵐ φ ∂μ.toMeasure, |(P.data V).stress x ρ A φ| ≤ B := by
  let t := 2 * (ρ / 4)
  have ht : 0 < t := by unfold t; linarith
  have ht' : t ≤ ρ := by unfold t; linarith
  obtain ⟨C,hC,hcap⟩ := separated_projection hl 0 hρ
  have hp : Continuous (fun A : Tensor => Shear.profile hcf.1 (P.W A) t) :=
    (continuous_const (y := (t^3)⁻¹)).smul ((move hcf.1 (-Real.log t)).continuous.comp
      (continuous_subtypeVal.comp P.W.continuous_of_finiteDimensional))
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨C * B, ?_⟩
  intro x A hA
  have h0 : ∀ᵐ φ ∂μ.toMeasure, |(P.data V).stress 0 ρ A φ| ≤ C * B := by
    rw [P.stress_smaller V hcf 0 ht ht']
    refine (hcap _ (Native.profile_mem hμ hcf.1 (P.W A) ht)).mono fun φ hφ =>
      hφ.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [LinearIsometry.norm_map]
    exact hB A hA
  rw [P.stress_shift V x]
  filter_upwards [shift_ae hμ x ((P.data V).stress 0 ρ A),
    (shift_preserving hμ x).quasiMeasurePreserving.ae h0] with φ he hb
  rw [he]
  exact hb

theorem shell_bound (hl : IsFullScalingLimit ν p μ) (hcf : IsConformalField μ Δ)
    (P : Native.Response hμ hcf.1) (hv : MagneticFamily ν p μ z V) :
    ShellBound (P.data V) := by
  intro ρ hρ S hS
  obtain ⟨B,hB⟩ := stress_bound hl hcf P V hρ hS
  obtain ⟨C,hC⟩ := magnetic_bound hl hv hρ
  refine ⟨max 0 (max B C), le_max_left _ _, ?_, ?_⟩
  · exact fun x A hA => (hB x A hA).mono fun _ h =>
      h.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun x => (hC x).mono fun _ h =>
      h.trans ((le_max_right _ _).trans (le_max_right _ _))

end StressTensor.IsingIII.OPE
end
