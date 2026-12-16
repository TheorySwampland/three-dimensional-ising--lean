module

public import UniqueCFT.Lattice.Loop.RetainedSlope

/-! Moving a bounded amount along the logarithmic axis. A one-sided
deficit at the original center and equality of means at the moving
center imply equality of means back at the original center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep FiniteArm
open Entropy.Sweep.Inner.Saturation
open scoped Topology

variable {ν : CriticalState} {y α B : ℝ} {F : ℕ → ℝ → ℝ} {t ξ : ℕ → ℝ}

theorem smooth_of_L1 (hα : 0 < α) (hi : ∀ j, Integrable (fun s => F j (t j+s)) (timeMeasure α))
    (he : Tendsto (fun j => ∫ s, |F j (t j+s)-y| ∂timeMeasure α) atTop (𝓝 0)) :
    Tendsto (fun j => smooth α (F j) (t j)) atTop (𝓝 y) := by
  have := timeMeasure.probability hα
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ he
  intro j
  have hu := abs_integral_le_integral_abs
    (f := fun s => F j (t j+s)-y) (μ := timeMeasure α)
  rw [integral_sub (hi j) (integrable_const y), timeMeasure.smooth hα, integral_const,
    probReal_univ,one_smul] at hu
  rwa [Real.dist_eq]

theorem pairReading_shifted (hα : 0 < α)
    (hx : ∀ s, Tendsto (fun j => pairLog (planeEntropy ν) (t j + s)) atTop (𝓝 y))
    (hξ : ∀ᶠ j in atTop, |ξ j| ≤ B) :
    Tendsto (fun j => pairReading ν α (t j + ξ j)) atTop (𝓝 y) := by
  have ht := shift_error hα (F := fun _ => pairLog (planeEntropy ν))
    (fun _ => (pair_continuous (planeStripEntropy ν)).measurable)
    (fun _ => pair_integrable ν hα _) (pairLog_L1 hα hx) hξ
  exact smooth_of_L1 (F := fun _ => pairLog (planeEntropy ν)) (t := fun j => t j + ξ j)
    hα (fun _ => pair_integrable ν hα _) ht

theorem smooth_recenter (hα : 0 < α) (hm : ∀ j, Measurable (F j))
    (hi : ∀ j u, Integrable (fun s => F j (u+s)) (timeMeasure α))
    (hl : Tendsto (fun j => ∫ s, max (y - F j (t j+s)) 0 ∂timeMeasure α) atTop (𝓝 0))
    (hξ : ∀ᶠ j in atTop, |ξ j| ≤ B)
    (hu : Tendsto (fun j => smooth α (F j) (t j+ξ j)) atTop (𝓝 y)) :
    Tendsto (fun j => smooth α (F j) (t j)) atTop (𝓝 y) := by
  have := timeMeasure.probability hα
  let G := fun j s => max (y - F j s) 0
  have hg : ∀ j, Measurable (G j) := fun j =>
    (measurable_const.sub (hm j)).max measurable_const
  have hgi (j) : Integrable (fun s => G j (t j+s)) (timeMeasure α) :=
    ((integrable_const y).sub (hi j (t j))).pos_part
  have hge (j s) : |G j s - 0| = G j s := by
    rw [sub_zero, abs_of_nonneg (show 0 ≤ G j s from le_max_right _ _)]
  have hgt : Tendsto (fun j => ∫ s, |G j (t j+s)-0| ∂timeMeasure α) atTop (𝓝 0) := by
    simp_rw [hge]
    exact hl
  have hmove := shift_error hα hg hgi hgt hξ
  simp_rw [hge] at hmove
  have hnorm : Tendsto (fun j => ∫ s, |F j (t j+ξ j+s)-y| ∂timeMeasure α) atTop (𝓝 0) := by
    have hv := (hu.sub_const y).add (hmove.const_mul 2)
    rw [sub_self,mul_zero,add_zero] at hv
    refine hv.congr fun j => ?_
    rw [integral_abs_deficit (hi j (t j+ξ j)), timeMeasure.smooth hα (F j)]
  have hx : ∀ᶠ j in atTop, |-ξ j| ≤ B := hξ.mono fun _ h => (abs_neg _).trans_le h
  have hh := shift_error (t := fun j => t j+ξ j) (u := fun j => -ξ j) hα hm
    (fun j => hi j _) hnorm hx
  simp only [add_neg_cancel_right] at hh
  exact smooth_of_L1 hα (fun j => hi j _) hh

end UniqueCFT.Selection.Loop
end
