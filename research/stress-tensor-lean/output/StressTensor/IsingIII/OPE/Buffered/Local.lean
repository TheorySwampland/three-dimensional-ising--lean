module

public import StressTensor.Joint.Probe.Bound
public import StressTensor.IsingIII.OPE.Exterior
import StressTensor.KernelScale.Center
import StressTensor.Native.Local
import StressTensor.Shear.Fusion.Support
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith

/-! The first prediction of the pair belongs to a bounded cube.
A second, separated projection gives an essential bound with a
constant independent of the center. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory Metric Submodule QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling
open UniqueCFT.Radial (Ambient localSpace_mono shift_ae)
open KernelScale (space)
open Joint

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {D : ShellData μ} {Δ ρ s c : ℝ} {e f : Point 2}

/-- Only a bounded inner cube and its separated exterior enter the
density bound. Translation moves both regions, without changing the law. -/
theorem uniform_projection (hl : IsFullScalingLimit ν p μ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (x : Point 2) (F : Ambient μ), F ∈ space μ (ball x (2 * (ρ / 4))) →
      ∀ᵐ ω ∂μ.toMeasure, |(space μ (exterior x ρ)).starProjection F ω| ≤ B * ‖F‖ := by
  obtain ⟨B,hB,hcap⟩ := separated_projection hl 0 hρ
  refine ⟨B,hB,?_⟩
  intro x F hF
  have hin : shiftLp hμ (-x) F ∈ space μ (ball 0 (2 * (ρ / 4))) := by
    apply KernelScale.unshift_mem hμ x
    simpa only [ball, Set.mem_ofPred_eq, dist_eq_norm, sub_zero] using hF
  have hb := hcap _ hin
  simp only [exterior, dist_zero_right, LinearIsometry.norm_map] at hb
  rw [exterior, KernelScale.projection_exterior hμ]
  filter_upwards [shift_ae hμ x ((space μ {y | ρ < ‖y‖}).starProjection (shiftLp hμ (-x) F)),
    (shift_preserving hμ x).quasiMeasurePreserving.ae hb] with ω he hω
  exact (congrArg abs he).trans_le hω

/-- The whole exterior prediction of a magnetic pair can be read
inside the conditioning cube. No joint bound on distant planes is used. -/
theorem pair_local (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hc : Coherent D) (x : Point 2) (he : radius e = 1) (hr : 0 < s) (ht : 2*s < ρ) :
    D.pairForecast x e s ρ ∈ space μ (ball x ρ) := by
  apply Native.exterior_mem hμ hs (mul_pos two_pos hr) ht
  refine localSpace_mono μ ?_ (Shear.Fusion.pair_local (D := D) (fun y => (hc y).2) x he hr)
  intro y hy
  rw [mem_ball, dist_eq_norm]
  exact (UniqueCFT.norm_le_euclidean_radius _).trans_lt hy

theorem error_local (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hc : Coherent D) (x : Point 2) (he : radius e = 1) (hf : radius f = 1)
    (hr : 0 < s) (ht : 2*s < ρ) :
    shellError D Δ c ρ x e f s ∈ space μ (ball x (2 * ρ)) := by
  have hρ := (mul_pos two_pos hr).trans ht
  have hg : ρ < 2 * ρ := by linarith
  have hm := localSpace_mono μ (ball_subset_ball (x := x) hg.le)
  exact sub_mem (smul_mem _ _ (hm (sub_mem (pair_local hμ hs hc x he hr ht)
    (pair_local hμ hs hc x hf hr ht)))) (smul_mem _ _ (((hc x).1 _).inside _ _ hρ hg))

/-- The pair forecasts and stress obey the same projection tower. -/
theorem project_error (hc : Coherent D) (x e f : Point 2) {t : ℝ} (ht : 0 < t) (hle : t < ρ) :
    (space μ (exterior x ρ)).starProjection (shellError D Δ c t x e f s) =
      shellError D Δ c ρ x e f s := by
  have hm : space μ (exterior x ρ) ≤ space μ (exterior x t) :=
    localSpace_mono μ fun _ hy => hle.trans hy
  have hp (v : Point 2) :
      (space μ (exterior x ρ)).starProjection (D.pairForecast x v s t) =
        D.pairForecast x v s ρ :=
    DFunLike.congr_fun (starProjection_comp_starProjection_of_le hm) (D.pairVector x v s)
  rw [shellError, shellError, map_sub, map_smul, map_sub, hp, hp, map_smul,
    ((hc x).1 _).project _ _ ht hle]

end StressTensor.IsingIII.OPE.Buffered
end
