module

public import UniqueCFT.Geometry.Pulse.Short.Annulus
public import UniqueCFT.Geometry.Pulse.FlatChannel
import Mathlib.Tactic.Linarith

/-!
A section through the annulus either lies in the central chart, lies in
the exterior development, or belongs to the common horizontal plane.
This applies simultaneously to both orientations of the cut.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set Metric

variable {w : ℝ} {f g : Profile} {q : Point} {z : ℂ} {t : Slice}

def box (w : ℝ) := rectangle (-w) w w

def outside (w : ℝ) := develop (closure (box w))ᶜ

def center (w : ℝ) := develop {z : ℂ | ‖z‖ < w/2}

theorem box_closed (hw : 0 < w) :
    closure (box w) = {z | |z.re| ≤ w ∧ z.im ∈ Icc 0 w} := by
  rw [box,closure_rectangle (neg_lt_self hw) hw]
  ext z
  exact and_congr abs_le.symm Iff.rfl

theorem closed_norm (hw : 0 < w) (hz : z ∈ closure (box w)) : ‖z‖ ≤ 2*w := by
  rw [box_closed hw] at hz
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg hz.2.1]
  linarith only [hz.1,hz.2.2]

theorem section_split (hw : 0 < w) (ht : plane '' annulus w ⊆ t.graph) (hq : q ∈ t.graph) :
    q ∈ outside w ∨ q ∈ center w ∨ ∃ z ∈ annulus w, q = plane z := by
  by_cases he : ∃ z ∈ annulus w, q = plane z
  · exact .inr (.inr he)
  have hd (z : ℂ) (hz : z ∈ annulus w) : spacelike q (plane z) :=
    t.separate hq (ht ⟨z,hz,rfl⟩) (fun e => he ⟨z,hz,e⟩)
  have hh (z : ℂ) (hz : z ∈ shadow q) : ‖z‖ < w/2 ∨ 2*w < ‖z‖ := by
    exact or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun hu =>
      mem_shadow.mp hz (hd z ⟨le_of_not_gt h,hu⟩)
  rcases hh _ (foot_mem q) with hv|hv
  · right
    left
    have hu := develop_of_positive (p := q) (F := fun z => w/2-‖z‖)
      (continuous_const.sub continuous_norm) (sub_pos.mpr hv)
      (fun z hz => hd z ⟨le_of_eq (sub_eq_zero.mp hz),by linarith only [hw,hz]⟩)
    exact fun z hz => sub_pos.mp (hu hz)
  left
  have hu := develop_of_positive (p := q) (F := fun z => ‖z‖-2*w)
    (continuous_norm.sub continuous_const) (sub_pos.mpr hv)
    (fun z hz => hd z ⟨by linarith only [hw,hz],le_of_eq (sub_eq_zero.mp hz)⟩)
  exact fun z hz hh => (sub_pos.mp (hu hz)).not_ge (closed_norm hw hh)

theorem Remote.zero_near (h : Remote w g) (hq : q ∈ center w) : g q.2.1 = 0 := by
  have he : |q.2.1| < w/2 := (Complex.abs_re_le_norm (foot q)).trans_lt (hq (foot_mem q))
  exact h.flat _ (by linarith only [he,h.pos])

theorem Inner.inside (k : Inner w f) {x : ℝ} (hx : f x ≠ 0) :
    profileEdge f x ∈ develop (closure (box w)) := by
  intro z hz
  have hs := inner_shadow k.pos (k.support x hx) (k.nonneg _) (k.height _) hz
  rw [box_closed k.pos]
  exact ⟨(Complex.abs_re_le_norm z).trans (by linarith only [hs.1,k.pos]),hs.2.1,
    hs.2.2.trans ((k.height x).trans (by linarith only [k.pos]))⟩

theorem Inner.far (k : Inner w f) {x : ℝ} (hx : f x ≠ 0)
    (hz : w/2 ≤ ‖z‖) : spacelike (plane z) (profileEdge f x) := by
  refine space_symm ?_
  exact of_not_not fun he => hz.not_gt
    (inner_shadow k.pos (k.support _ hx) (k.nonneg _) (k.height _) (mem_shadow.mpr he)).1

theorem Inner.zero_far (k : Inner w f) {x : ℝ} (hx : 3*w < |x|) : f x = 0 :=
  by_contra fun he => by linarith only [k.pos,hx,k.support x he]

theorem Remote.box_region (h : Remote w g) : develop (box w) ⊆ region g := by
  have ht : develop (box w) ⊆ shiftRail 0 ⁻¹' region g := by
    apply develop_above (open_rectangle _ _ _) (fun _ hz => hz.2.1)
    intro z hz x
    by_cases he : g x = 0
    · rw [he]
      simp only [spacelike,plane,sub_zero]
      exact add_pos_of_pos_of_nonneg (mul_pos hz.2.1 hz.2.1) (sq_nonneg _)
    have hu := closed_norm h.pos (subset_closure hz)
    exact h.project _ ((Complex.abs_re_le_norm z).trans hu)
      ((Complex.abs_im_le_norm z).trans hu) x he
  exact fun q hq => by simpa only [mem_preimage,shiftRail,sub_zero] using ht hq

theorem Remote.opposite_outside (h : Remote w g) : opposite g ⊆ outside w := by
  rw [outside,develop_exterior]
  exact interior_maximal (fun _ hp _ hq => space_symm (spacelike_opposite (h.box_region hq) hp))
    (isOpen_opposite g)

theorem Remote.retained (h : Remote w g) (k : Inner w f) (hq : q ∈ outside w)
    (hr : q ∈ region g) : q ∈ region (g+f) := by
  have hd := h.toRegular.add k.toRegular
  refine compact_region hd.continuous hd.compact (pos_of_mem hr) (fun x => ?_)
  by_cases he : f x = 0
  · simpa only [profileEdge,Pi.add_apply,he,add_zero] using region_test hr x
  have hx := k.support x he
  have hh := h.flat x (by linarith only [hx,h.pos])
  simpa only [profileEdge,Pi.add_apply,hh,zero_add] using
    spacelike_develop disjoint_compl_left hq (k.inside he)

theorem Remote.center_test (h : Remote w g) (k : Inner w f) (hq : q ∈ center w)
    (ht : OnGraph t (g+f)) (he : q ∈ t.graph) (hu : q.1 ≠ 0) (x : ℝ) :
    spacelike q (profileEdge f x) := by
  by_cases hx : g x = 0
  · simpa only [profileEdge,Pi.add_apply,hx,zero_add] using ht.test he hu x
  have hy := lt_of_not_ge fun hh => hx (h.flat _ hh)
  have hf := k.zero_far hy
  by_contra hh
  have hm : (⟨x,0⟩ : ℂ) ∈ shadow q := by
    rw [mem_shadow]
    simpa only [profileEdge,hf,plane] using hh
  have hv : |x| < w/2 := (Complex.abs_re_le_norm _).trans_lt (hq hm)
  linarith only [hv,hy,h.pos]

theorem Remote.center_forward (h : Remote w g) (k : Inner w f) (hq : q ∈ center w)
    (ht : OnGraph t (g+f)) (he : q ∈ t.graph) (hu : 0 < q.1) :
    q ∈ region f ∩ develop (box w) := by
  have hr := compact_region k.continuous k.compact hu (h.center_test k hq ht he hu.ne')
  have hb : q ∈ develop (above 0) := by
    rw [develop_above_plane]
    have hh := lt_cover hr q.2.1
    simp only [cover,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hh
    exact ⟨hu,(k.nonneg _).trans_lt hh⟩
  refine ⟨hr,fun z hz => ?_⟩
  have h₁ : |z.re| < w/2 := (Complex.abs_re_le_norm z).trans_lt (hq hz)
  have h₂ : z.im < w/2 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans_lt (hq hz)
  exact ⟨abs_lt.mp (by linarith only [h₁,h.pos]),hb hz,by linarith only [h₂,h.pos]⟩

theorem Remote.center_backward (h : Remote w g) (k : Inner w f) (hq : q ∈ center w)
    (ht : OnGraph t (g+f)) (he : q ∈ t.graph) (hu : q.1 < 0) :
    q ∈ opposite f :=
  compact_opposite k.continuous k.compact hu (h.center_test k hq ht he hu.ne)

end UniqueCFT.Geometry.Pulse.Short
end
