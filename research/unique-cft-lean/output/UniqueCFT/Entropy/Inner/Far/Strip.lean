module

public import UniqueCFT.Entropy.Inner.Far.Frame
public import UniqueCFT.Entropy.Inner.Far.Size
public import UniqueCFT.Entropy.Inner.Far.Window
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The portion already visited by the sweep stays above the bottom
of the comparison tubes. In particular, the newly visited portion
is bounded below by the original unswept shoulder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set Real Metric

variable {m r a p θ β l : ℝ} {z : ℂ}


namespace Column.Valid

variable {g : Column} (h : g.Valid)
include h

theorem low_shifted (hr : g.N ≤ r) (hx : -z.re ≤ 3*g.L') (hy : z.im ≤ -r/3) :
    z ∈ shifted g.β r 0 := by
  apply (shifted_iff h.half_range).mpr
  intro u hu
  have hs := sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans h.half_range.2.le)
  have hu' := (sin_le hu.1).trans hu.2
  have hw := (mul_le_mul_of_nonneg_left hx hs).trans
    (mul_le_mul_of_nonneg_right hu' (mul_nonneg (by norm_num) h.end_pos.le))
  have hv := (mul_le_mul_of_nonneg_left
    (show z.im + r - 0 ≤ 2*r/3 by linarith only [hy]) (h.cos_pos hu).le).trans
    (mul_le_of_le_one_left (by linarith only [hr,h.scale] : 0 ≤ 2*r/3) (cos_le_one _))
  simp only [above,align]
  linarith only [hw,hv,h.slope_span,hr,h.scale]

theorem history_bounds (hr : g.N ≤ r) (hp : p ∈ Icc 0 g.ρ) (hz : z ∈ g.history r p) :
    z ∈ g.top r p ∧ (align r p z).re ∈ Ioo (-(3*g.L)) (3*g.L') ∧
      0 < (align r p z).im := by
  have hl (hy : -r/3 ≤ z.im) : 0 < (align r p z).im := by
    simp only [align]
    linarith only [hy,hr,h.scale,h.depth_le,hp.2]
  rcases hz with hz|hz
  · have hy : -r/3 + g.φ (-z.re) < z.im := not_le.mp hz.2
    exact ⟨h.top_mono r hp.1 hz.1.2,hz.1.1.1,hl (by linarith only [hy,(h.range (-z.re)).1])⟩
  have hx := hz.1.1.1.1.1
  refine ⟨hz.2,hx,hl (le_of_not_gt ?_)⟩
  intro hy
  exact hz.1.1.2 (Or.inl (Or.inl (h.low_shifted hr hx.2.le hy.le)))

theorem height_right (hr : r ∈ Icc g.N (2*g.N)) :
    g.height r true ≤ -(12/25) * g.β * g.L' := by
  have hb : g.β / 2 ∈ Icc 0 (g.β/2) := ⟨h.half_range.1.le,le_rfl⟩
  have hc := h.cos_lower hb
  have ht : g.β / 2 < π/2 := by linarith only [h.angle.2]
  have hs : 1 / cos (g.β/2) - 1 ≤ g.β := by
    rw [sub_le_iff_le_add,div_le_iff₀ (h.cos_pos hb)]
    have he := one_sub_mul_le_cos hb.1 ht.le
    have hh := (div_le_one pi_pos).mpr (by linarith only [pi_gt_three] : 2 ≤ π)
    linarith only [he,mul_le_of_le_one_left hb.1 hh,
      mul_le_mul_of_nonneg_left hc h.aperture.1.le]
  have hl := mul_le_mul_of_nonneg_left hs (h.scale.trans_le hr.1).le
  have hu := mul_le_mul_of_nonneg_left (le_tan hb.1 ht) h.end_pos.le
  have hw := mul_le_mul_of_nonneg_left
    (show 50*r ≤ g.L' by linarith only [hr.2,h.far_end]) h.aperture.1.le
  simp only [height,ite_true]
  linarith only [hl,hu,hw]

theorem arm_radius (hr : r ∈ Icc g.N (2*g.N))
    (hx : z.re ∈ Ioo (-(3*g.L)) (3*g.L')) (hy : z.im ∈ Icc 0 (2*r)) :
    ‖z‖ ≤ 8*reach g.b*r := by
  have h₁ : |z.re| ≤ 3*g.L :=
    abs_le.mpr ⟨hx.1.le,by linarith only [hx.2,h.order_end]⟩
  have he : g.L ≤ reach g.b * r := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hr.1 (rpow_nonneg h.edge.1.le _)
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg hy.1]
  linarith only [he,h₁,hy.2,hr.2,h.far_end,h.order_end,h.scale]

omit h in
theorem bump_coordinates {i : Bool} (hp : p ≤ g.ρ) (hz : z ∈ g.bump r p i) :
    |(align r p z).re - g.anchor i| < 7*g.ρ ∧
      (align r p z).im < r + g.height r i + 3*g.ρ - p := by
  rw [bump,mem_ball,dist_eq_norm] at hz
  have hx := (Complex.abs_re_le_norm _).trans_lt hz
  have hy := (Complex.im_le_norm _).trans_lt hz
  simp only [Complex.sub_re,Complex.sub_im] at hx hy
  simp only [align]
  constructor
  · rw [abs_lt] at hx ⊢
    constructor <;> linarith only [hx.1,hx.2,hp]
  linarith only [hy]

end Column.Valid
end UniqueCFT.Entropy.Sweep.Inner.Far
end
