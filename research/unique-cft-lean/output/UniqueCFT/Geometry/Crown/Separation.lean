module

public import UniqueCFT.Geometry.Crown.Coordinate
import Mathlib.Tactic.Linarith

/-! A common metric separation predicate for the opening, the two
guards, the four cutting bands and the discarded remote pieces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Metric
variable {g : Layout} {P Q : Set ℂ} {i j : Bool} {z w : ℂ}

def Separated (g : Layout) (P Q : Set ℂ) : Prop :=
  ∀ z ∈ P, ‖z‖ ≤ 2*g.R ∧ ∀ w ∈ Q, g.δ ≤ dist z w

theorem Separated.disjoint (h : g.Separated P Q) : Disjoint P Q := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact g.positive.not_ge (by simpa using (h x hx).2 x hy)

theorem opening_bound (h : z ∈ g.opening) : ‖z‖ ≤ 2*g.R := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hi : |z.im| ≤ 4*g.d :=
    abs_le.mpr ⟨by linarith only [h.2.1], by linarith only [h.2.2.1,g.d_pos]⟩
  linarith only [h.1,hi,g.room,g.d_pos,g.X_pos]

theorem opening_near (h : z ∈ g.opening) (hd : dist z w < g.δ) : w ∈ g.patch := by
  have hr := (abs_sub_abs_le_abs_sub w.re z.re).trans
    ((re_dist _ _).trans (dist_comm w z).le)
  have hi := abs_le.mp (im_dist z w)
  exact ⟨by linarith only [hr,h.1,hd,g.thin,g.positive],
    by linarith only [hi.2,h.2.1,hd,g.thin,g.positive],
    by linarith only [hi.1,h.2.2.1,hd,g.thin,g.positive]⟩

theorem opening_patch (g : Layout) : g.opening ⊆ g.patch :=
  fun _ h => opening_near h (by simpa using g.positive)

theorem opening_separated (g : Layout) : g.Separated g.opening g.patchᶜ := by
  intro z hz
  exact ⟨opening_bound hz, fun _ hw => le_of_not_gt fun hd => hw (opening_near hz hd)⟩

theorem disk_offset (h : z ∈ g.disk j) : |g.offset j z| < 9*g.d/8 := by
  have he := (g.offset_dist j z (g.center j)).trans_lt (mem_ball.mp h)
  have hc : g.offset j (g.center j) = -(g.s*g.d) := by
    rw [offset, center, axis_axis]
    ring
  rw [hc,abs_lt] at he
  rw [abs_lt]
  have hp := mul_nonneg g.sine g.d_pos.le
  constructor <;> linarith only [hp,he.1,he.2,g.sd,g.d_pos]

theorem axis_positive (h : |g.offset j z| ≤ 2*g.d) : 0 < axis j z.re := by
  have hl := (abs_le.mp h).1
  rw [offset] at hl
  linarith only [hl,g.wide,g.d_pos]

theorem tight_offset (h : |g.offset j z| ≤ 2*g.d) :
    g.offset j z = |z.re| - g.X := g.offset_abs_of_pos _ _ (axis_positive h)

theorem disk_location (h : z ∈ g.disk j) :
    |(|z.re| - g.X)| < 9*g.d/8 ∧ -2*g.d < z.im ∧ z.im < g.d := by
  have ho := disk_offset h
  have hi := abs_lt.mp ((im_dist z (g.center j)).trans_lt (mem_ball.mp h))
  change -g.d < z.im - -g.c*g.d ∧ z.im - -g.c*g.d < g.d at hi
  rw [tight_offset (ho.le.trans (by linarith only [g.d_pos]))] at ho
  exact ⟨ho, by linarith only [hi.1,mul_le_mul_of_nonneg_right g.upper g.d_pos.le],
    by linarith only [hi.2,mul_pos g.c_pos g.d_pos]⟩

theorem joint_location (h : z ∈ g.joint) :
    |(|z.re| - g.X)| < 9*g.d/8 ∧ -2*g.d < z.im ∧ z.im < g.d :=
  h.elim disk_location disk_location

theorem close_offset (h : g.close j z) : g.offset j z = |z.re| - g.X :=
  tight_offset (h.2.trans (by linarith only [g.d_pos]))

theorem above_neg (h : z ∈ g.envelope) (j : Bool) : g.above j z < 0 := (h.2 j).1

theorem im_upper (h : z ∈ g.envelope) (ho : -(2*g.d) ≤ g.offset j z) :
    z.im < g.d/4 := by
  have ht : g.s * (-(2*g.d)) ≤ g.s * g.offset j z := mul_le_mul_of_nonneg_left ho g.sine
  have hb := above_neg h j
  rw [above] at hb
  by_contra! hs
  have hu := mul_le_mul_of_nonneg_left hs g.c_pos.le
  have hc := mul_le_mul_of_nonneg_right g.cosine g.d_pos.le
  linarith only [ht,hb,hu,hc,g.sd,g.d_pos]

theorem close_upper (h : z ∈ g.envelope) (hc : g.close j z) :
    z.im < g.d/4 :=
  im_upper h (by linarith only [(abs_le.mp hc.2).1,g.d_pos] : -(2*g.d) ≤ g.offset j z)

theorem horizontal_diff (g : Layout) (z w : ℂ) :
    |( |z.re| - g.X) - (|w.re| - g.X)| ≤ dist z w := by
  rw [sub_sub_sub_cancel_right]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (re_dist z w)

end UniqueCFT.Geometry.Crown.Layout
end
