module

public import UniqueCFT.Entropy.Strip.Lower.Asymptotic

/-! Approximating an infinite strip by a single, strictly separated
window with room for a fixed thickening. Choose a large fixed gap
first and then a sufficiently long block. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {J : ℝ → ℝ → ℝ → ℝ} {i : ℝ → ℝ} {C ζ z : ℝ}

/-- Lower approximation at fixed separation by arbitrarily long
rectangles of a fixed finite depth. No uniformity in depth is needed. -/
def RectangleApproximation (J : ℝ → ℝ → ℝ → ℝ) (i : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → ∀ ζ : ℝ, ζ < i z → ∃ D : ℝ, 0 < D ∧
    ∃ᶠ W : ℝ in atTop, ζ < J D W z / W

/-- The two successive continuum limits supply both the lower
approximation and the upper envelope. -/
theorem rectangle_bounds_of_limits {j : ℝ → ℝ → ℝ} (h : SeparatedBlocks J C)
    (hl : ∀ D z : ℝ, 0 < D → 0 < z →
      Tendsto (fun W : ℝ => J D W z / W) atTop (𝓝 (j D z)))
    (hd : ∀ z : ℝ, 0 < z → Tendsto (fun D : ℝ => j D z) atTop (𝓝 (i z)))
    (hm : ∀ z : ℝ, 0 < z → MonotoneOn (fun D => j D z) (Ioi 0)) :
    RectangleApproximation J i ∧ RectangleEnvelope J i C := by
  constructor
  · intro z hz ζ hζ
    obtain ⟨D, hD, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((hd z hz).eventually_const_lt hζ)).exists
    exact ⟨D, hD, ((hl D z hD hz).eventually_const_lt he).frequently⟩
  · apply h.envelope
    intro D z hD hz u hu
    have he : j D z ≤ i z := by
      apply ge_of_tendsto (hd z hz)
      filter_upwards [eventually_ge_atTop D] with x hx
      exact hm z hz hD (hD.trans_le hx) hx
    exact (hl D z hD hz).eventually_lt_const (he.trans_lt hu)

/-- A single window realizing a strict lower target. The height and
length margins are paid after fixing the gap. This argument does not
need the comparison constant or the target to be positive. -/
theorem RectangleApproximation.good_block (h : RectangleApproximation J i)
    (hz : 0 < z) (hζ : ζ < i z) (C e : ℝ) :
    ∃ D W g : ℝ, 0 < D ∧ 0 < W ∧ 0 < g ∧
      ζ * (W + 2*e + g) + 2*C*(3 + max (D+2*e) (W+2*e) / g) < J D W z := by
  obtain ⟨u, hu, hu'⟩ := exists_between hζ
  obtain ⟨D, hD, hW⟩ := h z hz u hu'
  have hlim : Tendsto (fun g : ℝ => 2*C/g) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨g, hg, hg'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually_lt_const (sub_pos.mpr hu))).exists
  have hp : 0 < u - ζ - 2*C/g := sub_pos.mpr hg'
  let a := ζ * (2*e + g) + 2*C*(3 + (2*e)/g)
  obtain ⟨W, he, hWD, hw⟩ := (hW.and_eventually ((eventually_ge_atTop D).and
    (eventually_gt_atTop (a / (u - ζ - 2*C/g))))).exists
  have hW' := hD.trans_le hWD
  refine ⟨D, W, g, hD, hW', hg, ?_⟩
  rw [max_eq_right (add_le_add_left hWD (2*e))]
  refine lt_trans ?_ ((lt_div_iff₀ hW').mp he)
  rw [div_lt_iff₀ hp] at hw
  dsimp only [a] at hw
  field_simp at hw ⊢
  linarith only [hw]

end UniqueCFT.Entropy.Sweep
end
