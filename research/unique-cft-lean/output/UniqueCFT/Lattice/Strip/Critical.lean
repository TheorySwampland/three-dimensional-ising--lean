module

public import UniqueCFT.Lattice.Strip.Bounds
public import UniqueCFT.Lattice.Strip.Lower.Actual
public import UniqueCFT.Entropy.Strip.Transfer

/-!
# Strip comparisons on the critical free state

The finite-volume input comes from the two separating shells of the
Gibbs model. A single pair of constants works for all widths, depths,
angles, displacements and aspect ratios in the stated ranges.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep QFTModel.Ising3D Filter Set
open scoped Topology

variable (ν : CriticalState)

theorem planeStripRate_bounded : BddAbove (stripRate (planeEntropy ν) '' Ioi 0) := by
  obtain ⟨_, _, hC, hd, h⟩ := exists_planeRectangleDomination ν
  exact (planeStripEntropy ν).bddAbove (planeBufferedExterior ν hC.le hd h)

theorem tendsto_planeStripRate :
    Tendsto (stripRate (planeEntropy ν)) atTop (𝓝 (stripCeiling (planeEntropy ν))) :=
  tendsto_stripCeiling (planeStripRate_monotone ν) (planeStripRate_bounded ν)

theorem planeStripGap_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ stripGap (planeEntropy ν) w :=
  stripGap_nonneg (planeStripRate_bounded ν) hw

/-- Uniform control across all positive widths, including widths smaller
than the lattice separation threshold. -/
theorem planeStripGap_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ w : ℝ, 0 < w → w * stripGap (planeEntropy ν) w ≤ B := by
  obtain ⟨C, d, hC, hd, h⟩ := exists_planeRectangleDomination ν
  let p := stripCeiling (planeEntropy ν)
  refine ⟨max C (d * |p|), hC.trans_le (le_max_left _ _), ?_⟩
  intro w hw
  rcases le_total d w with hl | hl
  · apply le_trans _ (le_max_left _ _)
    rw [mul_comm]
    exact (le_div_iff₀ hw).mp (planeStripGap_bounds ν hC.le hd h hl).2
  · apply le_trans _ (le_max_right _ _)
    have hn := stripRate_nonneg (planeEntropy_submodular ν) (planeEntropy_translation ν)
      (planeEntropy_nonneg ν) (planeEntropy_siteBound ν) hw.le
    exact mul_le_mul hl ((sub_le_self _ hn).trans (le_abs_self p))
      (planeStripGap_nonneg ν hw) hd.le

/-- The two comparisons are simultaneous and independent of any choice
of a subsequential field limit. -/
theorem planeStrip_comparison :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      (∀ w m θ : ℝ, 0 < w → 8 ≤ m → 0 < θ → 8*θ ≤ 1 → d ≤ θ*w →
        stripGap (planeEntropy ν) w ≤
          stripMI (planeEntropy ν) ((m+2*θ)*w) ((m^2+m+2*θ)*w) ((1-2*θ)*w) / (m^2*w) +
          50*C/(m*θ*w)) ∧
      (∀ w D W g : ℝ, 0 < D → 0 < w → 0 < W → 0 < g → d ≤ g →
        (stripMI (planeEntropy ν) D W w - 2*C*(3+max D W/g))/(W+g) ≤
          stripGap (planeEntropy ν) w) := by
  obtain ⟨C, d, hC, hd, h⟩ := exists_planeRectangleDomination ν
  exact ⟨C, d, hC, hd,
    fun _ _ _ => planeStripGap_upper ν hC.le hd h,
    fun _ _ _ _ => planeStripGap_lower ν hC.le hd h⟩

/-- Only finite-window data and the continuum geometry enter this
version of the strip transfer theorem. -/
theorem planeStrip_transfer {J : ℝ → ℝ → ℝ → ℝ} {i : ℝ → ℝ} {N r : ℕ → ℝ}
    {w A : ℝ} (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop (𝓝 w))
    (hw : 0 < w) (hi : ContinuousAt i w) (hj : RectangleEnvelope J i A)
    (ha : RectangleApproximation J i) (hu : RectangleUpper (planeEntropy ν) J N r w)
    (hl : RectangleLower (planeEntropy ν) J N r w) :
    Tendsto (fun n => N n * stripGap (planeEntropy ν) (N n*r n)) atTop (𝓝 (i w)) := by
  obtain ⟨C, d, hC, hd, h⟩ := exists_planeRectangleDomination ν
  exact (planeStripEntropy ν).tendsto_stripGap (planeBufferedExterior ν hC.le hd h)
    (planeSeparatedStrips ν hd h) (stripPartition_of_domination ν hC.le h)
    (regionEntropy_exteriorMonotone (planeLaw ν)) hC.le hN hr hw hi hj ha hu hl

end UniqueCFT
end
