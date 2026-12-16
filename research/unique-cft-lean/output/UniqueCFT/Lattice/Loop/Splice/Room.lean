module

public import UniqueCFT.Lattice.Loop.Splice.Distant
import Mathlib.Tactic.Linarith

/-! The distant wings have a strict margin after doubling the two
constants. On the backward side the sign of the transverse coordinate
alone controls the positive real half-plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart

variable {g : Bend} {r b L : ℝ} {z : ℂ}

private theorem room_gap_pos (hr : 0 < r) (hn : line r z ≠ 0) : 0 < gap r z := by
  apply lt_of_le_of_ne (gap_nonneg _ _)
  intro he
  rw [eq_comm,gap_dist,sq_eq_zero_iff,dist_eq_zero] at he
  apply hn
  rw [he,line]
  change min (min 0 r) (2*r-‖(⟨0,r⟩:ℂ)‖) = 0
  have hu := Complex.norm_le_abs_re_add_abs_im (⟨0,r⟩:ℂ)
  change ‖(⟨0,r⟩:ℂ)‖ ≤ |(0:ℝ)|+|r| at hu
  rw [abs_zero,zero_add,abs_of_pos hr] at hu
  rw [min_eq_left hr.le,min_eq_left (by linarith only [hu,hr])]

private theorem remote_lower (hr : 0 < r) (hx : 0 < z.re) (hn : line r z < 0) :
    r*z.re/2 < gap r z := by
  rcases lt_or_ge z.im 0 with hy|hy
  · rw [gap]
    have ht := pow_le_pow_left₀ hr.le (show r ≤ r-z.im by linarith only [hy]) 2
    linarith only [ht,sq_nonneg (r-z.re),mul_pos hr hx]
  have hz : 2*r < ‖z‖ := by
    by_contra! he
    exact hn.not_ge (le_min (le_min hx.le hy) (sub_nonneg.mpr he))
  have hu : ‖z‖^2 = z.re^2+z.im^2 := (components false z).symm
  have hv := (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have hw := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  have hi := mul_lt_mul_of_pos_left hz hr
  rw [gap]
  linarith only [hu,mul_le_mul_of_nonneg_left hv hr.le,mul_le_mul_of_nonneg_left hw hr.le,
    hi,sq_nonneg (‖z‖-2*r)]

private theorem Guard.tail_room (h : Guard g r b) (hn : line r z < 0) :
    2*(2*b*(2*r*z.re)) < gap r z := by
  rcases lt_or_ge 0 z.re with hx|hx
  · have he := mul_le_mul_of_nonneg_right h.small
      (mul_nonneg h.reserve.pos.le hx.le)
    linarith only [he,remote_lower h.reserve.pos hx hn]
  have he := mul_nonpos_of_nonneg_of_nonpos (mul_pos h.size h.reserve.pos).le hx
  linarith only [he,room_gap_pos h.reserve.pos hn.ne]

theorem Guard.remote_room (h : Guard g r b) (hl : 4*r ≤ L) (i : Bool) :
    Splice.remote g r b L i ⊆ room g r b L i := by
  let D := {z : ℂ | g.d/64 ≤ orient i (line r z)} ∩ ({z : ℂ | ‖z‖ ≤ L} ∩
    ({z : ℂ | height r z ≤ curvature*gap r z} ∩
      {z : ℂ | if i then True else 2*gap r z ≤ b*(2*r*z.re)}))
  have hc : IsClosed D := by
    have hm : Continuous (fun z => orient i (line r z)) := by
      cases i <;> simp only [orient,line,Bool.false_eq_true,↓reduceIte] <;> fun_prop
    have ht : Continuous (height r) := by unfold height; fun_prop
    have hg : Continuous (gap r) := by unfold gap; fun_prop
    unfold D
    apply (isClosed_le continuous_const hm).inter
    apply (isClosed_le continuous_norm continuous_const).inter
    apply (isClosed_le ht (continuous_const.mul hg)).inter
    cases i
    · exact isClosed_le (continuous_const.mul hg) (by fun_prop)
    exact isClosed_univ
  have hd : Splice.remote g r b L i ⊆ D := by
    apply closure_minimal _ hc
    rintro z ⟨hz,hz'⟩
    change g.d/64 ≤ |line r z| at hz'
    cases i
    · change z ∈ head g r b at hz
      rw [abs_of_pos (h.inlet hz)] at hz'
      exact ⟨hz',by change ‖z‖ ≤ L; linarith only [hl,h.head_norm hz,h.reserve.pos],hz.1.2.1.le,hz.1.2.2.le⟩
    change z ∈ tail g r b L at hz
    rw [abs_of_neg (h.outlet hz)] at hz'
    exact ⟨hz',hz.1.2.2.2.le,hz.1.2.1.le,trivial⟩
  intro z hz
  obtain ⟨ha,hb,hc',he⟩ := hd hz
  change g.d/64 ≤ orient i (line r z) at ha
  change ‖z‖ ≤ L at hb
  change height r z ≤ curvature*gap r z at hc'
  have hi : 0 < orient i (line r z) := by linarith only [ha,g.radius]
  have hn : line r z ≠ 0 := by
    intro ht
    cases i <;> simp [orient,ht] at hi
  have hp := room_gap_pos h.reserve.pos hn
  refine ⟨by linarith only [ha,g.radius],by linarith only [hb,hl,h.reserve.pos],
    by linarith only [hc',mul_pos curvature_pos hp],?_⟩
  cases i
  · change 2*gap r z ≤ b*(2*r*z.re) at he
    change 2*gap r z < 2*b*(2*r*z.re)
    linarith only [he,hp]
  exact h.tail_room (neg_pos.mp hi)

end UniqueCFT.Entropy.Sweep.Splice
end
