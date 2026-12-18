module

public import StressTensor.Charge.Basic
public import StressTensor.Ward.Test
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! In scaled coordinates the compact dilation response is
`-div(x f) + Δ f`. Its divergence part has zero integral. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge.Window

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {f : Point 2 → ℝ}

def flux (f : Point 2 → ℝ) (i : Fin 3) (x : Point 2) : ℝ :=
  fderiv ℝ (fun y : Point 2 => y i * f y) x (Pi.single i 1)

def response (Δ : ℝ) (f : Point 2 → ℝ) (x : Point 2) : ℝ :=
  -(∑ i, flux f i x) + Δ * f x

theorem flux_continuous (hs : ContDiff ℝ ∞ f) (i : Fin 3) : Continuous (flux f i) :=
  (((contDiff_apply ℝ _ i).mul hs).continuous_fderiv (by simp)).clm_apply continuous_const

theorem flux_compact (hc : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (flux f i) := by
  have h : HasCompactSupport (fun y : Point 2 => y i * f y) := hc.mul_left
  exact h.fderiv_apply ℝ (Pi.single i 1)

theorem flux_integral (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i : Fin 3) :
    (∫ x, flux f i x) = 0 := by
  let g := fun y : Point 2 => y i * f y
  have hg : ContDiff ℝ ∞ g := (contDiff_apply ℝ _ i).mul hs
  have hgc : HasCompactSupport g := hc.mul_left
  have hu := (flux_continuous hs i).integrable_of_hasCompactSupport (flux_compact hc i)
    (μ := volume)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Point 2 => (1 : ℝ)) (g := g) (v := Pi.single i 1)
    (by simp) (by simp only [one_mul]; exact hu)
    (by simpa only [one_mul] using hg.continuous.integrable_of_hasCompactSupport hgc (μ := volume))
    (fun x _ => differentiableAt_const _) (fun x _ => hg.differentiable (by simp) x)
  simpa [flux, g] using h

theorem response_continuous (hs : ContDiff ℝ ∞ f) (Δ : ℝ) :
    Continuous (response Δ f) :=
  (continuous_finsetSum _ fun i _ => flux_continuous hs i).neg.add
    (continuous_const.mul hs.continuous)

theorem response_compact (hc : HasCompactSupport f) (Δ : ℝ) :
    HasCompactSupport (response Δ f) := by
  have hs : HasCompactSupport (fun x => ∑ i, flux f i x) := by
    simp only [Fin.sum_univ_three]
    exact ((flux_compact hc 0).add (flux_compact hc 1)).add (flux_compact hc 2)
  exact hs.neg.add hc.mul_left

theorem response_integral (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hm : (∫ x, f x) = 1) (Δ : ℝ) : (∫ x, response Δ f x) = Δ := by
  have hu (i : Fin 3) : Integrable (flux f i) volume :=
    (flux_continuous hs i).integrable_of_hasCompactSupport (flux_compact hc i)
  unfold response
  rw [integral_add, integral_neg, integral_finsetSum _ (fun i _ => hu i), integral_const_mul, hm]
  · simp [flux_integral hs hc]
  · exact (integrable_finsetSum Finset.univ (fun i _ => hu i)).neg
  · exact (hs.continuous.integrable_of_hasCompactSupport hc).const_mul Δ

end StressTensor.Charge.Window
end
