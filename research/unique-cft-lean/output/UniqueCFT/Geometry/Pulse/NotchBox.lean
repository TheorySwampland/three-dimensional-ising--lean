module

public import UniqueCFT.Geometry.Pulse.NotchInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A rectangular opening and the surrounding patch. A small
perturbation expands the patch and narrows the opening, preserving the
horizontal reserve and the depth of each projected change. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Wedge

def rectangle (l r h : ℝ) : Set ℂ := {z | z.re ∈ Ioo l r ∧ z.im ∈ Ioo 0 h}

theorem open_rectangle (l r h : ℝ) : IsOpen (rectangle l r h) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem bounded_rectangle (l r h : ℝ) : Bornology.IsBounded (rectangle l r h) := by
  have hk := Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_Icc (a := l) (b := r)).prod (isCompact_Icc (a := (0:ℝ)) (b := h)))
  exact hk.isBounded.subset (fun _ hx => ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩)

theorem closure_rectangle {l r h : ℝ} (hl : l < r) (hh : 0 < h) :
    closure (rectangle l r h) = {z | z.re ∈ Icc l r ∧ z.im ∈ Icc 0 h} := by
  change closure (Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Ioo l r ×ˢ Ioo 0 h)) = _
  rw [← Homeomorph.preimage_closure, closure_prod_eq,closure_Ioo hl.ne,closure_Ioo hh.ne]
  rfl

variable {a L β : ℝ} {i j : Rails a L} {w : NotchInterval i j β}

/-- A choice of a perturbation parameter, after the tilt is fixed. -/
structure NotchBox (s : NotchScale w) where
  t : ℝ
  pos : 0 < t
  small : t < s.r * β

namespace NotchBox

variable {s : NotchScale w} (o : NotchBox s)

def left : ℝ := w.b + 2*w.m - o.t
def right : ℝ := w.d - 2*w.m + o.t
def depth : ℝ := 64*(s.r*β) + 2*o.t
def start : ℝ := w.b + 5*w.m + o.t
def stop : ℝ := w.d - 5*w.m - o.t

def window := rectangle o.left o.right o.depth
def opening := rectangle o.start o.stop (2*(s.r*β))
def core := o.window \ closure o.opening

theorem window_open : IsOpen o.window := open_rectangle _ _ _
theorem opening_open : IsOpen o.opening := open_rectangle _ _ _
theorem core_open : IsOpen o.core := o.window_open.sdiff isClosed_closure
theorem window_bounded : Bornology.IsBounded o.window := bounded_rectangle _ _ _
theorem opening_bounded : Bornology.IsBounded o.opening := bounded_rectangle _ _ _
theorem core_bounded : Bornology.IsBounded o.core := o.window_bounded.subset sdiff_subset

theorem edges : w.b+w.m < o.left ∧ o.left < o.start ∧ o.start < o.stop ∧
    o.stop < o.right ∧ o.right < w.d-w.m := by
  simp only [left,right,start,stop]
  have hm := w.buffer
  have hl := w.length
  have ht := o.pos
  have hs := o.small
  have hn := s.narrow
  constructor <;> [linarith; constructor <;> [linarith;constructor <;> [linarith;
    constructor <;> linarith]]]

theorem heights : 0 < 2*(s.r*β) ∧ 2*(s.r*β) < o.depth ∧ o.depth < 72*(s.r*β) := by
  have hr := mul_pos s.positive w.positive
  unfold depth
  exact ⟨by linarith only [hr],by linarith only [hr,o.pos],by linarith only [hr,o.small]⟩

theorem closed_opening : closure o.opening =
    {z | z.re ∈ Icc o.start o.stop ∧ z.im ∈ Icc 0 (2*(s.r*β))} :=
  closure_rectangle o.edges.2.2.1 o.heights.1

theorem shoulder {z : ℂ} (hz : z ∈ closure o.opening) (hp : 0 < z.im) : z ∈ o.window := by
  rw [o.closed_opening] at hz
  exact ⟨⟨o.edges.2.1.trans_le hz.1.1,hz.1.2.trans_lt o.edges.2.2.2.1⟩,
    ⟨hp,hz.2.2.trans_lt o.heights.2.1⟩⟩

theorem inside : o.opening ⊆ o.window :=
  fun _ hz => o.shoulder (subset_closure hz) hz.2.1

theorem opening_exists : o.opening.Nonempty := by
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr o.edges.2.2.1
  obtain ⟨y,hy⟩ := nonempty_Ioo.mpr o.heights.1
  exact ⟨⟨x,y⟩,hx,hy⟩

theorem core_exists : o.core.Nonempty := by
  obtain ⟨z,hz⟩ := o.opening_exists
  obtain ⟨y,hy⟩ := nonempty_Ioo.mpr o.heights.2.1
  refine ⟨⟨z.re,y⟩,⟨(o.inside hz).1,⟨o.heights.1.trans hy.1,hy.2⟩⟩,?_⟩
  rw [o.closed_opening]
  exact fun h => hy.1.not_ge h.2.2

theorem range {z : ℂ} (hz : z ∈ o.window) :
    z.re ∈ Ioo (w.b+w.m) (w.d-w.m) ∧ z.im ∈ Ioo 0 (72*(s.r*β)) :=
  ⟨⟨o.edges.1.trans hz.1.1,hz.1.2.trans o.edges.2.2.2.2⟩,
    ⟨hz.2.1,hz.2.2.trans o.heights.2.2⟩⟩

theorem horizontal {x y : ℝ} (hx : j.g x ≠ i.g x) (hy : |y-x| ≤ s.r*β) :
    y ∈ Ioo o.start o.stop := by
  obtain ⟨h₁,h₂⟩ := w.range x hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  rw [mem_Ioo,start,stop]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,o.small,s.narrow,w.buffer]

end NotchBox
end UniqueCFT.Geometry.Pulse
end
