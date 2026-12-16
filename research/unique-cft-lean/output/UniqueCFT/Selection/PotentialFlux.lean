module

public import UniqueCFT.Selection.PotentialShift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Pass to the limit through the trimmed square. The original time
increments have an integrable envelope. After the change of variables
we require just a lower bound and pointwise convergence. Clipping at the
limiting derivative implements the needed one-sided convergence theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

/-- An integrated lower bound from pointwise convergence and a common
integrable negative bound. The majorant for the positive part can vary. -/
theorem integral_le_of_lower_limit {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {D : ι → Ω → ℝ} {F W : Ω → ℝ} {d : ℝ}
    (hi : ∀ᶠ h in l, Integrable (D h) μ) (hf : Integrable F μ) (hw : Integrable W μ)
    (hlower : ∀ᶠ h in l, ∀ᵐ z ∂μ, -W z ≤ D h z)
    (hlim : ∀ᵐ z ∂μ, Tendsto (fun h => D h z) l (𝓝 (F z)))
    (hmean : Tendsto (fun h => ∫ z, D h z ∂μ) l (𝓝 d)) :
    (∫ z, F z ∂μ) ≤ d := by
  let C (h : ι) := D h ⊓ F
  have hc : ∀ᶠ h in l, Integrable (C h) μ := hi.mono fun _ hh => hh.inf hf
  have ht : Tendsto (fun h => ∫ z, C h z ∂μ) l (𝓝 (∫ z, F z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |F z| + |W z|)
      (hc.mono fun _ hh => hh.aestronglyMeasurable) ?_ (hf.abs.add hw.abs) ?_
    · filter_upwards [hlower] with h hh
      filter_upwards [hh] with z hz
      rw [Real.norm_eq_abs]
      change |min (D h z) (F z)| ≤ _
      apply abs_le.mpr
      constructor
      · exact le_min (by linarith only [hz, le_abs_self (W z), abs_nonneg (F z)])
          (by linarith only [neg_le_abs (F z), abs_nonneg (W z)])
      · exact (min_le_right _ _).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    · filter_upwards [hlim] with z hz
      change Tendsto (fun h => min (D h z) (F z)) l (𝓝 (F z))
      simpa only [min_self] using hz.min (tendsto_const_nhds (x := F z))
  apply le_of_tendsto_of_tendsto ht hmean
  filter_upwards [hi, hc] with h hh hh'
  exact integral_mono hh' hh inf_le_left

variable {a b r d : ℝ} {E : ℝ → ℝ × ℝ → ℝ} {F W : ℝ × ℝ → ℝ}

/-- The contribution of the omitted strips tends to zero. -/
theorem lowerSquare.boundary_limit
    (hi : ∀ᶠ h in 𝓝[>] (0 : ℝ), Integrable (E h) (labelSquare a b))
    (hw : Integrable W (labelSquare a b))
    (hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂labelSquare a b, |E h z| ≤ W z) :
    Tendsto (fun h => ∫ z in (lowerSquare a b h)ᶜ, E h z ∂labelSquare a b)
      (𝓝[>] 0) (𝓝 0) := by
  let D (h : ℝ) := (lowerSquare a b h)ᶜ.indicator (E h)
  have ht : Tendsto (fun h => ∫ z, D h z ∂labelSquare a b)
      (𝓝[>] 0) (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ) ∂labelSquare a b)) := by
    refine tendsto_integral_filter_of_dominated_convergence W ?_ ?_ hw ?_
    · exact hi.mono fun h hh =>
        (hh.indicator (lowerSquare.measurable a b h).compl).aestronglyMeasurable
    · filter_upwards [hb] with h hh
      filter_upwards [hh] with z hz
      exact (norm_indicator_le_norm_self _ _).trans ((Real.norm_eq_abs _).le.trans hz)
    · filter_upwards [labelSquare.trim a b] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hz] with h hh
      exact (indicator_of_notMem (notMem_compl_iff.mpr hh.1) _).symm
  simp only [D, integral_zero, integral_indicator (lowerSquare.measurable _ _ _).compl] at ht
  exact ht

/-- The time increment has the same integrated limit after trimming
and translating. -/
theorem shiftedSquare.limit (hab : a < b)
    (hi : ∀ᶠ h in 𝓝[>] (0 : ℝ), Integrable (E h) (labelSquare a b))
    (hw : Integrable W (labelSquare a b))
    (hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂labelSquare a b, |E h z| ≤ W z)
    (hmean : Tendsto (fun h => ∫ z, E h z ∂labelSquare a b) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun h => ∫ z, shiftedSquare a b h (E h) z ∂labelSquare a b) (𝓝[>] 0) (𝓝 d) := by
  have ht := hmean.sub (lowerSquare.boundary_limit hi hw hb)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hi] with h hh hh'
  rw [shiftedSquare.integral hab (le_of_lt hh),
    ← integral_add_compl (lowerSquare.measurable a b h) hh', add_sub_cancel_right]

end UniqueCFT.Selection
end
