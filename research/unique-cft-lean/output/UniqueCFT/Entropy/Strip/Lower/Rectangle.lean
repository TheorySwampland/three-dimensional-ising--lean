module

public import UniqueCFT.Entropy.Strip.Lower.Row

/-! Existence and identification of both limits of the continuum strip
rate. The input consists only of inequalities for finite rectangles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

/-- Finite paired-rectangle information. These are physical hypotheses
on the continuum net. They assume neither a length nor a depth limit. -/
structure RectangleLaw (J : ℝ → ℝ → ℝ → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ D L z : ℝ, 0 < D → 0 ≤ L → 0 < z → 0 ≤ J D L z
  mono : ∀ D D' L L' z : ℝ, 0 < D → D ≤ D' → 0 ≤ L → L ≤ L' → 0 < z →
    J D L z ≤ J D' L' z
  linear : ∀ D L z : ℝ, 0 < D → D ≤ L → 0 < z → J D L z ≤ C * (1 + L / z)
  blocks : SeparatedBlocks J C

/-- Rate at fixed finite depth. -/
def rectangleDepth (J : ℝ → ℝ → ℝ → ℝ) (D z : ℝ) : ℝ :=
  limUnder atTop (fun L : ℝ => J D L z / L)

/-- Rate of the entire strip, obtained by exhausting the depth. -/
def rectangleRate (J : ℝ → ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  sSup ((fun D => rectangleDepth J D z) '' Ioi 0)

variable {J : ℝ → ℝ → ℝ → ℝ} {C D z : ℝ}

namespace RectangleLaw

theorem row (h : RectangleLaw J C) (hD : 0 < D) (hz : 0 < z) :
    RowLaw (fun L => J D L z) D C 0 where
  nonneg L hL := h.nonneg D L z hD hL hz
  mono := fun L hL L' _ hLL => h.mono D D L L' z hD le_rfl hL hLL hz
  repeat_le W g hW hg _ := h.blocks D W z g hD hW hz hg
  linear := by
    refine ⟨C/z, C, ?_⟩
    filter_upwards [eventually_ge_atTop D] with L hL
    exact (h.linear D L z hD hL hz).trans_eq (by ring)

theorem length_limit (h : RectangleLaw J C) (hD : 0 < D) (hz : 0 < z) :
    Tendsto (fun L : ℝ => J D L z / L) atTop (𝓝 (rectangleDepth J D z)) :=
  (h.row hD hz).tendsto

theorem depth_mono (h : RectangleLaw J C) (hz : 0 < z) :
    MonotoneOn (fun D => rectangleDepth J D z) (Ioi 0) := by
  intro D hD E hE he
  apply le_of_tendsto_of_tendsto (h.length_limit hD hz) (h.length_limit hE hz)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  exact div_le_div_of_nonneg_right (h.mono _ _ _ _ _ hD he hL le_rfl hz) hL

theorem depth_le (h : RectangleLaw J C) (hD : 0 < D) (hz : 0 < z) :
    rectangleDepth J D z ≤ C / z := by
  apply le_of_tendsto_of_tendsto (h.length_limit hD hz) (tendsto_affine_div (C/z) C)
  filter_upwards [eventually_ge_atTop D] with L hL
  apply div_le_div_of_nonneg_right _ (hD.le.trans hL)
  exact (h.linear D L z hD hL hz).trans_eq (by ring)

theorem depth_bounded (h : RectangleLaw J C) (hz : 0 < z) :
    BddAbove ((fun D => rectangleDepth J D z) '' Ioi 0) := by
  refine ⟨C/z, ?_⟩
  rintro _ ⟨D, hD, rfl⟩
  exact h.depth_le hD hz

theorem depth_limit (h : RectangleLaw J C) (hz : 0 < z) :
    Tendsto (fun D => rectangleDepth J D z) atTop (𝓝 (rectangleRate J z)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_, ⟨D, hD, rfl⟩, ht⟩ := exists_lt_of_lt_csSup
      (Set.nonempty_Ioi.image (fun D => rectangleDepth J D z)) ha
    filter_upwards [eventually_ge_atTop D] with E hE
    exact ht.trans_le (h.depth_mono hz hD ((show 0 < D from hD).trans_le hE) hE)
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    exact lt_of_le_of_lt (le_csSup (h.depth_bounded hz) (mem_image_of_mem _ hD)) ha

theorem rate_le (h : RectangleLaw J C) (hz : 0 < z) : rectangleRate J z ≤ C/z := by
  apply le_of_tendsto (h.depth_limit hz)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  exact h.depth_le hD hz

theorem rate_nonneg (h : RectangleLaw J C) (hz : 0 < z) : 0 ≤ rectangleRate J z := by
  apply ge_of_tendsto (h.depth_limit hz)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  apply ge_of_tendsto (h.length_limit hD hz)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact div_nonneg (h.nonneg _ _ _ hD hL.le hz) hL.le

theorem bounds (h : RectangleLaw J C) :
    RectangleApproximation J (rectangleRate J) ∧ RectangleEnvelope J (rectangleRate J) C :=
  rectangle_bounds_of_limits h.blocks (fun _ _ => h.length_limit) (fun _ => h.depth_limit)
    (fun _ => h.depth_mono)

/-- A finite row of magnetic windows with linear information gives the
nonzero lower rate. Its depth may depend on the separation. -/
theorem rate_lower (h : RectangleLaw J C) (hz : 0 < z) {c : ℝ}
    (hl : ∃ D : ℝ, 0 < D ∧ ∃ᶠ L : ℝ in atTop, c/z ≤ J D L z / L) :
    c/z ≤ rectangleRate J z := by
  obtain ⟨D, hD, hL⟩ := hl
  apply le_trans _ (le_csSup (h.depth_bounded hz) (mem_image_of_mem _ hD))
  by_contra! hu
  exact (hL.and_eventually ((h.length_limit hD hz).eventually_lt_const hu)).exists.elim
    (fun _ hh => hh.2.not_ge hh.1)

end RectangleLaw

end UniqueCFT.Entropy.Sweep
end
