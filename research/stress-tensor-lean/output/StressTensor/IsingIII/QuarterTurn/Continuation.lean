module

public import StressTensor.IsingIII.QuarterTurn.Wedge
public import StressTensor.IsingIII.QuarterTurn.Window
import UniqueCFT.Analysis.Modular.Limit.Truncate
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Continue the real boost identity separately on each bounded
frequency window. Holomorphy of scalar pairings suffices, including
at the two ends of the closed range of rotation angles. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open Set
open UniqueCFT.Modular (standard low low_tendsto motion_low_apply)
open UniqueCFT.Modular.Inclusion (smooth smooth_real smooth_differentiable low_adjoint)
open UniqueCFT.GNS.Spectrum (boostUnitary)

/-- The closed band swept out by real boosts of the quarter circle. -/
def band : Set ℂ := {w | 0 ≤ w.im ∧ w.im ≤ Real.pi / 2}

theorem band_connected : IsPreconnected band :=
  ((convex_halfSpace_ge Complex.imLm.isLinear 0).inter
    (convex_halfSpace_le Complex.imLm.isLinear (Real.pi / 2))).isPreconnected

theorem real_mem_band (t : ℝ) : (t : ℂ) ∈ band :=
  ⟨(Complex.ofReal_im _).ge, (Complex.ofReal_im _).le.trans (half_pos Real.pi_pos).le⟩

theorem vertical_mem_band {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ Real.pi / 2) :
    (α : ℂ) * Complex.I ∈ band := by
  simpa only [band, mem_ofPred_eq, Complex.mul_I_im, Complex.ofReal_re] using And.intro ha hb

theorem eq_on_band {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f band)
    (hg : AnalyticOnNhd ℂ g band) (he : ∀ t : ℝ, f t = g t) : EqOn f g band := by
  apply hf.eqOn_of_preconnected_of_mem_closure hg band_connected (real_mem_band 0)
  apply mem_closure_of_tendsto ((Complex.continuous_ofReal.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact ⟨he t, fun ht' => ht.ne' (Complex.ofReal_injective ht')⟩

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable (h : IsMagneticCFTLimit ν z μ R Δ) {ξ : GNS.space R} {F : ℂ → GNS.space R}

include h

/-- Analytic uniqueness applies before removing the low-frequency cutoff. -/
theorem continue_window (hs : Standard R)
    (hf : ∀ u, AnalyticOnNhd ℂ (fun w => ⟪u, F w⟫_ℂ) band)
    (hr : ∀ t : ℝ, F t = boostUnitary R 0 t ξ) (n : ℕ) {w : ℂ} (hw : w ∈ band) :
    Modular.Inclusion.smooth (standard hs.1 hs.2) n w ξ = low (standard hs.1 hs.2) n (F w) := by
  let S := standard hs.1 hs.2
  apply ext_inner_left ℂ
  intro u
  have ha := low_adjoint S n
  rw [ContinuousLinearMap.star_eq_adjoint] at ha
  have he (y : GNS.space R) : ⟪low S n u, y⟫_ℂ = ⟪u, low S n y⟫_ℂ := by
    simpa only [ha] using ContinuousLinearMap.adjoint_inner_left (low S n) y u
  have hd : Differentiable ℂ (fun z => ⟪u, smooth S n z ξ⟫_ℂ) :=
    (innerSL ℂ u).differentiable.comp
      ((smooth_differentiable S n).clm_apply (differentiable_const ξ))
  have hu : EqOn (fun z => ⟪u, smooth S n z ξ⟫_ℂ) (fun z => ⟪low S n u, F z⟫_ℂ) band := by
    apply eq_on_band (fun z _ => hd.analyticAt z) (hf _)
    intro t
    rw [he, hr, ← motion_eq h hs, motion_low_apply, smooth_real]
  exact (hu hw).trans (he (F w))

/-- Exhausting the windows proves domain membership and evaluates the
imaginary boost on the actual Hilbert space. -/
theorem continue_graph (hf : ∀ u, AnalyticOnNhd ℂ (fun w => ⟪u, F w⟫_ℂ) band)
    (hr : ∀ t : ℝ, F t = boostUnitary R 0 t ξ)
    {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ Real.pi / 2) :
    Graph R α ξ (F ((α : ℂ) * Complex.I)) := by
  have hs := standard_right h
  refine ⟨hs, (low_tendsto (standard hs.1 hs.2) _).congr fun n => ?_⟩
  exact (continue_window h hs hf hr n (vertical_mem_band ha hb)).symm

end StressTensor.IsingIII.QuarterTurn
end
