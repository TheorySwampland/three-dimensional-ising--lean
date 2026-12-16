module

public import UniqueCFT.Entropy.Repair.Join.Internal
public import UniqueCFT.Entropy.Repair.Join.WindowCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recenter a measured root within the same circular arc. The
opposite shoulder is added to the true window only for an upper
bound. Its inverse image at the root is an ordinary signed link. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join

open Geometry Geometry.FourArc Geometry.RepairField Sweep Sweep.Anchor Set MeasureTheory Real

structure Half where
  convex : Bool
  vertex : ℝ → ℝ → ℝ → Plane
  start : ℝ → Plane
  stop : ℝ → Plane
  dir : ℝ
  direction : dir = -1 ∨ dir = 1
  measurable : ∀ a, Measurable (fun z : ℝ × ℝ => vertex z.1 z.2 a)

namespace Half

variable (h : Half) {N R r a β x φ : ℝ}

def signed (R r : ℝ) := if h.convex then r else -R
def other (R r : ℝ) := if h.convex then R else r
def length (a : ℝ) := opening (h.start a) (h.stop a)
def bearing (a x : ℝ) := angle (h.start a) + h.dir * (if h.convex then 1 else -1) * x
def center (R r a x : ℝ) :=
  circleArc (h.vertex R r a) (normal (angle (h.start a))) (h.signed R r) (h.bearing a x)

theorem positive (hR : 0 < R) (hr : 0 < r) : 0 < |h.signed R r| ∧ 0 < h.other R r := by
  unfold signed other
  cases h.convex <;> simp [hR,hr,hR.ne',hr.ne']

theorem total (hR : 0 < R) (hr : 0 < r) : |h.signed R r| + h.other R r = R+r := by
  unfold signed other
  cases h.convex <;> simp [abs_of_pos hR,abs_of_pos hr,add_comm]

theorem turn (hR : 0 < R) (hr : 0 < r) (a x : ℝ) :
    h.bearing a x = angle (h.start a) + h.dir * sign (h.signed R r) * x := by
  unfold bearing signed
  cases h.convex <;> simp [sign_of_pos hr,sign_of_neg (neg_lt_zero.mpr hR)]

theorem point (hR : 0 < R) (hr : 0 < r) (a x : ℝ) :
    h.center R r a x = position (h.vertex R r a) (angle (h.start a)) (h.signed R r) h.dir x := by
  rw [center,h.turn hR hr]
  rfl

theorem translate (hR : 0 < R) (hr : 0 < r) (a x φ : ℝ) :
    position (h.vertex R r a) (angle (h.start a)) (h.signed R r) h.dir (x+φ) =
      position (h.center R r a x) (h.bearing a x) (h.signed R r) h.dir φ := by
  rw [RepairField.position,RepairField.position,center,h.turn hR hr]
  rw [show angle (h.start a) + h.dir*sign (h.signed R r)*(x+φ) =
    angle (h.start a) + h.dir*sign (h.signed R r)*x + h.dir*sign (h.signed R r)*φ by ring]
  exact (reanchor _ _ _ _ _).symm

theorem center_measurable (a x : ℝ) :
    Measurable (fun z : ℝ × ℝ => h.center z.1 z.2 a x) := by
  have hs : Measurable (fun z : ℝ × ℝ => h.signed z.1 z.2) := by
    unfold signed
    cases h.convex
    · exact measurable_fst.neg
    · exact measurable_snd
  exact (h.measurable a).add (hs.smul measurable_const)

def link (f : ℝ → ℝ) : Link where
  role := if h.convex then .first else .second
  vertex R r a := h.center R r a (f a)
  bearing a := h.bearing a (f a)
  enlarge := true
  direction := h.dir
  measurable a := h.center_measurable a (f a)

theorem link_signed (f : ℝ → ℝ) (R r : ℝ) : (h.link f).signed R r = h.signed R r := by
  unfold Link.signed link signed
  cases h.convex <;> rfl

theorem link_other (f : ℝ → ℝ) (R r : ℝ) :
    (h.link f).opposite R r = h.other R r := by
  unfold Link.opposite link other
  cases h.convex <;> rfl

theorem link_total (f : ℝ → ℝ) (s : ℝ) : (h.link f).total s = s := by
  unfold Link.total link
  cases h.convex <;> rfl

def Matched := ∀ {N R r a β x : ℝ} {g : Bend},
    0 < N → 0 < R → 0 < r → r ≤ 2*R → R ≤ 2*r →
    Ordered a → β ≤ a → x ∈ Icc 0 (h.length a/2) →
    g.T = N*(R+r) → g.Opening β → N*|h.signed R r| ∈ g.interval →
    g.Trap (g.T/128) (N*|h.signed R r|)
      (g.localAt (N*|h.signed R r|) ⁻¹'
        (localSide (FourArc.region (N*R) (N*r) a) N
          (position (h.vertex R r a) (angle (h.start a)) (h.signed R r) h.dir x)
          (angle (h.start a) + h.dir * sign (h.signed R r) * x) (h.signed R r) h.dir ∪
          Shoulder.joint (N*|h.signed R r|) β (N*h.other R r) β))

theorem aligned (hm : h.Matched) {f : ℝ → ℝ} (hf : ∀ a, Ordered a → f a ∈ Icc 0 (h.length a/2)) :
    Aligned (h.link f) := by
  intro a β ho hb N R r g hn hR hr h₁ h₂ ht hg hi
  rw [link_signed] at hi
  rw [link_total] at ht
  have hh := hm hn hR hr h₁ h₂ ho hb (hf a ho) ht hg hi
  simp only [Link.compared,Link.side,link_signed,link_other]
  rw [← h.turn hR hr,← h.point hR hr] at hh
  exact hh

end Half
end UniqueCFT.Entropy.Repair.Join
end
