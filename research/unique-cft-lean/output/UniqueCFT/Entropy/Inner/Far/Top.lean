module

public import UniqueCFT.Entropy.Inner.Far.Size
public import UniqueCFT.Entropy.Inner.Far.Window
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every supporting line puts the small top caps beneath the
four-depth translate of the unmodified shoulder. Both cap centers are
placed using the actual tangent rays of that shoulder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Real Set Metric

def rayLine (r θ x : ℝ) := r * (1 / cos θ - 1) - x * tan θ

variable {g : Column} {r p θ : ℝ} {z : ℂ}

namespace Valid
variable (h : g.Valid)
include h

theorem shifted_iff : z ∈ shifted g.β r p ↔
    ∀ θ ∈ Icc 0 (g.β/2), z.im < rayLine r θ (-z.re) + p := by
  unfold shifted
  rw [Set.mem_ofPred_eq, Shoulder.mem_left_iff_support r _ h.half_range]
  refine forall_congr' fun θ => forall_congr' fun hθ => ?_
  have hc := h.cos_pos hθ
  simp only [Shoulder.support, up, Complex.sub_im, Complex.sub_re, sub_zero,
    rayLine, tan_eq_sin_div_cos]
  field_simp
  constructor <;> intro he <;> linarith only [he]

theorem rayLine_floor (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 (g.β/2)) (x : ℝ) :
    -(x * tan θ) ≤ rayLine r θ x := by
  have hc := (one_le_div (h.cos_pos hθ)).mpr (cos_le_one θ)
  unfold rayLine
  linarith only [mul_nonneg hr (sub_nonneg.mpr hc)]

theorem right_line (hr : 0 ≤ r) {x : ℝ} (hx : r ≤ x) (hθ : θ ∈ Icc 0 (g.β/2)) :
    rayLine r (g.β/2) x ≤ rayLine r θ x := by
  let a := g.β/2
  have ha : a ∈ Icc 0 (g.β/2) := ⟨h.half_range.1.le,le_rfl⟩
  have hu : g.β/2 < π/2 := by linarith only [h.angle.2]
  have htan := strictMonoOn_tan.monotoneOn
    (show θ ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith only [hθ.1,pi_pos],hθ.2.trans_lt hu⟩)
    (show a ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith only [ha.1,pi_pos],hu⟩) hθ.2
  have hs : 0 ≤ x - r * sin a :=
    sub_nonneg.mpr ((mul_le_of_le_one_right hr (sin_le_one _)).trans hx)
  have hc := h.cos_pos hθ
  have hd := h.cos_pos ha
  have he : rayLine r a x = r * (cos a - 1) - (x-r*sin a) * tan a := by
    rw [rayLine,tan_eq_sin_div_cos]
    field_simp
    linarith only [congrArg (fun y => r*y) (sin_sq_add_cos_sq a)]
  have hf : r * (cos a - 1) - (x-r*sin a) * tan θ ≤ rayLine r θ x := by
    have hv := mul_le_of_le_one_right hr (cos_le_one (a-θ))
    rw [cos_sub] at hv
    rw [rayLine,tan_eq_sin_div_cos]
    field_simp
    linarith only [hv]
  rw [he]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left htan hs) _).trans hf

theorem height_line (hr : r ∈ Icc g.N (2*g.N)) (i : Bool) (hθ : θ ∈ Icc 0 (g.β/2)) :
    g.height r i ≤ rayLine r θ (g.anchor i) := by
  have hr' := h.scale.le.trans hr.1
  cases i
  · simp only [height, anchor, Bool.false_eq_true, ↓reduceIte]
    exact (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr h.length_pos.le) (h.tangent_nonneg hθ))).trans (h.rayLine_floor hr' hθ _)
  · exact h.right_line hr' (by linarith only [h.far_end,h.scale,hr.2] : r ≤ g.L') hθ

omit h in
theorem bump_extent (i : Bool) (hz : z ∈ g.bump r g.ρ i) :
    |(-z.re) - g.anchor i| < 7*g.ρ ∧ z.im < g.height r i + 3*g.ρ := by
  have hd := mem_ball.mp hz
  have hx := (Complex.abs_re_le_norm _).trans_lt (show ‖z - _‖ < _ from
    (dist_eq_norm _ _).symm.trans_lt hd)
  have hy := (Complex.abs_im_le_norm _).trans_lt (show ‖z - _‖ < _ from
    (dist_eq_norm _ _).symm.trans_lt hd)
  simp only [Complex.sub_re,Complex.sub_im] at hx hy
  rw [abs_lt] at hx hy ⊢
  exact ⟨⟨by linarith only [hx.2],by linarith only [hx.1]⟩,by linarith only [hy.2]⟩

theorem bump_cover (hr : r ∈ Icc g.N (2*g.N)) (i : Bool) :
    g.bump r g.ρ i ⊆ shifted g.β r (4*g.ρ) := by
  intro z hz
  obtain ⟨hx,hy⟩ := bump_extent i hz
  refine h.shifted_iff.mpr fun θ hθ => ?_
  have he := h.height_line hr i hθ
  have hd := mul_le_mul ((abs_lt.mp hx).2.le) (h.tangent_le hθ)
    (h.tangent_nonneg hθ) (by linarith only [h.depth_pos])
  have hh := mul_le_mul_of_nonneg_left h.aperture.2 h.depth_pos.le
  unfold rayLine at he ⊢
  linarith only [he,hd,hh,h.depth_pos,hy]

theorem top_cover (hr : r ∈ Icc g.N (2*g.N)) :
    g.top r g.ρ ⊆ shifted g.β r (4*g.ρ) :=
  union_subset (union_subset (shifted_mono h.angle le_rfl (by linarith only [h.depth_pos]))
    (h.bump_cover hr false)) (h.bump_cover hr true)

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
