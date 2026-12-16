module

public import UniqueCFT.Geometry.Pulse.ProjectedBarrier
public import UniqueCFT.Geometry.Pulse.SliceLine
import Mathlib.Tactic.Linarith

/-!
# The part between two cuts of a deformed rail tube

The two end arcs are fixed. On the null planes only the values
between their endpoints enter the definition of the open domain.
All projection statements are in the unreflected disk frame.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

structure RailPiece (R : ℝ) where
  left : ℝ → Point
  right : ℝ → Point
  edge : Bool → ℝ → ℝ

namespace RailPiece

variable {R : ℝ} (a : RailPiece R)

def span (i : Bool) : Set ℝ :=
  Icc (a.left (orient i R)).2.1 (a.right (orient i R)).2.1

def side (i : Bool) (x : ℝ) : Point := (a.edge i x,x,orient i R)

def border : Set Point :=
  a.left '' Icc (-R) R ∪ a.right '' Icc (-R) R ∪ ⋃ i : Bool, a.side i '' a.span i

def margin (z : ℝ × ℝ) : ℝ :=
  min (R - |z.2|) (min (z.1 - (a.left z.2).2.1) ((a.right z.2).2.1 - z.1))

def body : Set Point :=
  {p | 0 < a.margin p.2 ∧ ∀ z ∈ a.border, spacelike p z}

structure Regular : Prop where
  left_cont : Continuous a.left
  right_cont : Continuous a.right
  edge_cont : ∀ i, Continuous (a.edge i)
  left_u : ∀ u, (a.left u).2.2 = u
  right_u : ∀ u, (a.right u).2.2 = u

variable {a} {z : ℝ × ℝ} {x y : Point} {f : Slice}

theorem margin_pos : 0 < a.margin z ↔
    |z.2| < R ∧ (a.left z.2).2.1 < z.1 ∧ z.1 < (a.right z.2).2.1 := by
  simp only [margin, lt_min_iff, sub_pos]

theorem mem_body : x ∈ a.body ↔ (|x.2.2| < R ∧ (a.left x.2.2).2.1 < x.2.1 ∧
    x.2.1 < (a.right x.2.2).2.1) ∧ ∀ z ∈ a.border, spacelike x z := by
  simp only [body, mem_ofPred_eq, margin_pos]

namespace Regular

variable (h : a.Regular)
include h

theorem continuous_margin : Continuous a.margin := by
  have hl := h.left_cont
  have hr := h.right_cont
  unfold margin
  fun_prop

theorem compact_border : IsCompact a.border := by
  refine ((isCompact_Icc.image h.left_cont).union (isCompact_Icc.image h.right_cont)).union
    (isCompact_iUnion fun i => isCompact_Icc.image ?_)
  have he := h.edge_cont i
  unfold side
  fun_prop

theorem open_body : IsOpen a.body :=
  (isOpen_lt continuous_const (h.continuous_margin.comp continuous_snd)).inter
    (isOpen_spacelike_family h.compact_border (f := id) continuous_id)

theorem edge_excluded (hx : x ∈ a.border) : ¬ 0 < a.margin x.2 := by
  rw [margin_pos]
  rintro ⟨hu,hl,hr⟩
  rcases hx with (⟨u,_,rfl⟩ | ⟨u,_,rfl⟩) | hx
  · simp [h.left_u] at hl
  · simp [h.right_u] at hr
  · obtain ⟨i,⟨u,_,rfl⟩⟩ := mem_iUnion.mp hx
    cases i <;> simp only [side,orient_true,orient_false,abs_neg] at hu <;>
      exact (le_abs_self R).not_gt hu

theorem margin_zero (hz : a.margin z = 0) : ∃ p ∈ a.border, p.2 = z := by
  obtain ⟨x,u⟩ := z
  have hm := hz.ge
  simp only [margin, le_min_iff, sub_nonneg] at hm
  have hu := abs_le.mp hm.1
  rcases hm.2.1.eq_or_lt with hl | hl
  · exact ⟨_,Or.inl (Or.inl (mem_image_of_mem a.left hu)),Prod.ext hl (h.left_u u)⟩
  rcases hm.2.2.eq_or_lt with hr | hr
  · exact ⟨_,Or.inl (Or.inr (mem_image_of_mem a.right hu)),Prod.ext hr.symm (h.right_u u)⟩
  have he : |u| = R := hm.1.eq_or_lt.resolve_right fun hu =>
    (margin_pos.mpr ⟨hu,hl,hr⟩).ne hz.symm
  obtain ⟨i,hi⟩ : ∃ i : Bool, u = orient i R := by
    rcases (abs_eq ((abs_nonneg u).trans hm.1)).mp he with h₁|h₁
    · exact ⟨true,h₁⟩
    · exact ⟨false,h₁⟩
  subst u
  exact ⟨_,Or.inr (mem_iUnion.mpr ⟨i,mem_image_of_mem (a.side i)
    (show x ∈ a.span i from hm.2)⟩),rfl⟩

variable (hf : a.border ⊆ f.graph)
include hf

theorem causal (hx : x ∈ a.body) (hy : y ∈ f.graph) (hn : ¬spacelike x y) :
    0 < a.margin y.2 := by
  refine Slice.projected_barrier hy hn h.continuous_margin hx.1 ?_
  intro z hz
  obtain ⟨p,hp,he⟩ := h.margin_zero hz
  exact ⟨p,hf hp,he,hx.2 p hp⟩

theorem graph_mem (hy : y ∈ f.graph) (hm : 0 < a.margin y.2) : y ∈ a.body :=
  ⟨hm,fun _ hz => f.separate hy (hf hz) fun e => h.edge_excluded hz (e ▸ hm)⟩

theorem on_graph (hy : y ∈ f.graph) : y ∈ a.body ↔ 0 < a.margin y.2 :=
  ⟨fun h => h.1, h.graph_mem hf hy⟩

end Regular
end RailPiece
end UniqueCFT.Geometry.Pulse
end
