module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalCover
import Mathlib.Tactic.Linarith

/-! Separation of the two small disk groups in the reversed cut.
Their distance is controlled by the retained thickness of the first
cut, independently of the opening in the original disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Metric Curve Set

variable {p : Track} {B U V : Set ℂ} {q : ℝ} {z w : ℂ} {i j : Bool}

theorem arm_dist (hq : 0 < q) (hz : z ∈ arm p q i j) : dist z (center p q j) ≤ 4*q := by
  rw [← go_norm]
  have he : go p q j z ∈ tube q (-(3*q)) (3*q) := by
    cases i
    · exact tube_mono le_rfl (by linarith only [hq]) _ hz.1
    exact tube_mono (by linarith only [hq]) le_rfl _ hz.1
  obtain ⟨a,ha,ht⟩ := (mem_tube_iff_exists
    (show -(3*q) ≤ 3*q by linarith only [hq])).mp he
  have hl := norm_le_norm_sub_add (go p q j z) (a:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hl
  linarith only [hl,ht,abs_le.mpr ha]

theorem group_distance (hq : 0 < q) (hs : q ≤ p.ρ/1024)
    (hz : dist z (center p q true) ≤ 4*q) (hw : dist w (center p q false) ≤ 4*q) :
    margin p q ≤ dist z w := by
  have hi : q-(-p.ρ-q) ≤ dist (center p q false) (center p q true) :=
    (le_abs_self _).trans (cross_lip true (center p q false) (center p q true))
  have ht := dist_triangle (center p q false) w (center p q true)
  rw [dist_comm _ w] at ht
  have hu := dist_triangle w z (center p q true)
  rw [dist_comm w z] at hu
  linarith only [hi,hu,ht,hz,hw,hq,hs,margin_small p q]

variable (h : Vertical p B U V) (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024)

theorem group_bound {k : ℕ} (hz : z ∈ (h.line q hq).gate.group k) :
    dist z (center p q (ArcLoop.Reverse.tag k)) ≤ 4*q := by
  rcases hz with (hu|hb)|hv
  · exact arm_dist (i := false) hq hu
  · exact (show dist z (center p q (ArcLoop.Reverse.tag k)) < q from hb).le.trans
      (by linarith only [hq])
  exact arm_dist (i := true) hq hv

include hl hs in
theorem bounded : ∀ z ∈ (h.line q hq).support,
    ‖z‖ + 2*(h.line q hq).δ ≤ (h.line q hq).R := by
  intro z hz
  have hh := room_bound p hq hs (h.support_room hq hl hs hz)
  change ‖z‖ + 2*margin p q ≤ 1024*p.ρ
  linarith only [hh,margin_small p q,hs,p.size]

theorem ends (_hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024) :
    Disjoint ((h.line q hq).ends false) ((h.line q hq).ends true) := by
  rw [h.ends_eq,h.ends_eq]
  have ha (j : Bool) : Disjoint (arm p q false j) (arm p q true j) :=
    (left_right_disjoint q (by linarith only [hq] : 0 ≤ 3*q)
      (by linarith only [hq] : 0 ≤ 3*q)).preimage (go p q j)
  apply disjoint_left.mpr
  rintro z (hx|hx) (hy|hy)
  · exact disjoint_left.mp (ha false) hx hy
  · exact (margin_pos p hq).not_ge ((group_distance hq hs (arm_dist hq hy) (arm_dist hq hx)).trans_eq
      (dist_self z))
  · exact (margin_pos p hq).not_ge ((group_distance hq hs (arm_dist hq hx) (arm_dist hq hy)).trans_eq
      (dist_self z))
  exact disjoint_left.mp (ha true) hx hy

theorem groups (_hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024) :
    ∀ k < (h.line q hq).count,
      (h.line q hq).gate.separated ((h.line q hq).gate.group k) ((h.line q hq).gate.before k) := by
  intro k hk
  change k < 2 at hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · right
    intro z hz _
    simp only [Gate.before,ArcLoop.Reverse.collect_none,union_empty,mem_empty_iff_false] at hz
  left
  intro z hz _
  refine ⟨?_,?_⟩
  · have ht : dist z (center p q true) ≤ 4*q := h.group_bound hq hz
    have he := dist_triangle z (center p q true) 0
    rw [dist_zero_right,dist_zero_right] at he
    have hm := Complex.norm_le_abs_re_add_abs_im (center p q true)
    rw [center_re,abs_zero,zero_add] at hm
    change ‖center p q true‖ ≤ |-p.ρ-q| at hm
    rw [abs_of_neg (by linarith only [p.size,hq] : -p.ρ-q < 0)] at hm
    change ‖z‖ ≤ 1024*p.ρ
    linarith only [ht,he,hm,hs,p.size]
  intro w hw _
  rw [Gate.before,ArcLoop.Reverse.collect_first,ArcLoop.Reverse.collect_first,
    ArcLoop.Reverse.collect_first] at hw
  exact group_distance hq hs (h.group_bound hq hz) (h.group_bound hq (k := 0) hw)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
