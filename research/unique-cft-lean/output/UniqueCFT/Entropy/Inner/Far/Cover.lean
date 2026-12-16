module

public import UniqueCFT.Entropy.Inner.Far.Roof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The visited part of the column, after centering at the moving
disk, fits inside the union of the two finite wings. The same
comparison set works at every sweep height. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set Real Metric

variable {m r a p θ β l : ℝ} {z : ℂ}


namespace Column.Valid

variable {g : Column} (h : g.Valid)
include h

theorem back_cover (hr : g.N ≤ r) (hi : ‖z‖ ≤ 8*reach g.b*r)
    (hx : z.re ∈ Icc (-(3*g.L)) 0) (hy : 0 ≤ z.im) (ht : above (tilt g.b) z < r) :
    z ∈ back (8*reach g.b) (tilt g.b) r := by
  have hs := sin_nonneg_of_nonneg_of_le_pi h.tilt_pos.le (h.tilt_range.2.trans h.half_range.2.le)
  have hc := (h.cos_pos h.tilt_range).le
  apply of_back _ hi
  · have he := mul_le_mul_of_nonneg_left hx.1 hs
    have hw := mul_le_mul_of_nonneg_right (sin_le h.tilt_pos.le) h.length_pos.le
    have hu := mul_nonneg hc hy
    rw [abs_lt,above]
    exact ⟨by linarith only [he,hw,hu,h.tilt_span,h.scale,hr],ht⟩
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hc hx.2).trans (mul_nonneg hs hy))

theorem skew_cover (hr : g.N ≤ r) (hi : ‖z‖ ≤ 8*reach g.b*r)
    (hx : z.re ∈ Icc 0 (3*g.L')) (hy : z.im ∈ Ico 0 r) :
    z ∈ front (8*reach g.b) (-skew g.β) r := by
  have hs := sin_nonneg_of_nonneg_of_le_pi h.skew_pos.le
    (by linarith only [h.skew_le,pi_gt_three])
  have hc : 0 ≤ cos (skew g.β) :=
    cos_nonneg_of_mem_Icc ⟨by linarith only [h.skew_pos,pi_pos],
      by linarith only [h.skew_le,pi_gt_three]⟩
  refine of_front ?_ hi ?_
  · rw [along,sin_neg,cos_neg,neg_mul,sub_neg_eq_add]
    exact add_nonneg (mul_nonneg hc hx.1) (mul_nonneg hs hy.1)
  have hl := (mul_le_mul_of_nonneg_left hx.2 hs).trans
    (mul_le_mul_of_nonneg_right (sin_le h.skew_pos.le) (by linarith only [h.end_pos]))
  rw [abs_lt,above,cos_neg,sin_neg,neg_mul]
  constructor
  · linarith only [hl,h.skew_span,h.scale,hr,mul_nonneg hc hy.1]
  linarith only [hy.2,mul_nonneg hs hx.1,mul_le_of_le_one_left hy.1 (cos_le_one (skew g.β))]

theorem outgoing_cover (hr : r ∈ Icc g.N (2*g.N))
    (hx : z.re ∈ Ico 0 (3*g.L')) (hy : 0 ≤ z.im)
    (ht : ∀ a ∈ Icc 0 (3*g.β/8), above a z < r) :
    z ∈ outgoing (8*reach g.b) (tilt g.b) (3*g.β/8) (skew g.β) r := by
  have he : z.im < r := by
    simpa only [above,sin_zero,cos_zero,zero_mul,one_mul,zero_add] using
      ht 0 ⟨le_rfl,by linarith only [h.aperture.1]⟩
  have hr' := h.scale.trans_le hr.1
  have hi := h.arm_radius hr
    (show z.re ∈ Ioo (-(3*g.L)) (3*g.L') from
      ⟨by linarith only [hx.1,h.length_pos],hx.2⟩)
    (show z.im ∈ Icc 0 (2*r) from ⟨hy,by linarith only [hr',he]⟩)
  have hf (a : ℝ) (ha : a ∈ Icc 0 (3*g.β/8)) : z ∈ front (8*reach g.b) a r :=
    front_of_support (mul_nonneg (by norm_num) (rpow_nonneg h.edge.1.le _)) hr'.le hi hx.1 hy
      ⟨ha.1,by linarith only [ha.2,h.aperture.2,pi_gt_three]⟩
      (fun u hu => ht u ⟨hu.1,hu.2.trans ha.2⟩)
  exact ⟨⟨hf _ ⟨h.tilt_pos.le,by linarith only [h.tilt_le,h.aperture.1]⟩,
    hf _ ⟨by linarith only [h.aperture.1],le_rfl⟩⟩,h.skew_cover hr.1 hi ⟨hx.1,hx.2.le⟩ ⟨hy,he⟩⟩

theorem arm (hr : r ∈ Icc g.N (2*g.N)) (hp : p ∈ Icc 0 g.ρ) :
    g.history r p ⊆ align r p ⁻¹' (back (8*reach g.b) (tilt g.b) r ∪
      outgoing (8*reach g.b) (tilt g.b) (3*g.β/8) (skew g.β) r) := by
  intro z hz
  obtain ⟨ht,hx,hy⟩ := h.history_bounds hr.1 hp hz
  rcases le_total (align r p z).re 0 with hu|hu
  · obtain ⟨hl,hw⟩ := h.back_roof hr hp ht hu hy.le
    exact Or.inl (h.back_cover hr.1 (h.arm_radius hr hx ⟨hy.le,hl⟩) ⟨hx.1.le,hu⟩ hy.le hw)
  exact Or.inr (h.outgoing_cover hr ⟨hu,hx.2⟩ hy.le (h.front_roof hr hp ht hu hy.le))

end Column.Valid
end UniqueCFT.Entropy.Sweep.Inner.Far
end
