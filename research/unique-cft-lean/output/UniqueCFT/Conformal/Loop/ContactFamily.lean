module

public import UniqueCFT.Lattice.Loop.ContactState
public import UniqueCFT.Conformal.Loop.ContactResize
public import UniqueCFT.Lattice.Loop.ContactChart
import Mathlib.Tactic.Linarith

/-!
Fit the measured cuts to a countable system of short intervals in
relative width. On each interval one aperture moves outward and the
two far thresholds move inward. Every state then grows strictly
without a further rescaling.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve LineCut Narrow

variable {m q : ℝ} {both : Bool} {F G : ℝ → ℝ → Set ℂ} {A B : Set ℂ} {c : Chart}

theorem unit_range (hq : q ∈ Ioo (1/4:ℝ) (2/3)) : ContactRange 1 q :=
  ⟨⟨by linarith only [hq.1],by linarith only [hq.2]⟩,hq.1.le,
    by linarith only [hq.2],by norm_num⟩

theorem ContactPair.full (h : ContactPair A B) :
    closure ((A \ closure B) ∪ (B \ closure A) ∪ (A ∩ B)) = closure (A ∪ B) := by
  refine Subset.antisymm (closure_mono (union_subset
    (union_subset_union sdiff_subset sdiff_subset) (inter_subset_left.trans subset_union_left))) ?_
  apply (closure_without_seam (h.first.union h.second) (h.cover_first.union h.cover_second)).trans
  apply closure_mono
  intro z hz
  rcases hz.1 with ha|hb
  · by_cases he : z ∈ B
    · exact Or.inr ⟨ha,he⟩
    exact Or.inl (Or.inl ⟨ha,fun hi => hz.2 (Or.inr ⟨hi,fun hx => he (interior_subset hx)⟩)⟩)
  by_cases he : z ∈ A
  · exact Or.inr ⟨he,hb⟩
  exact Or.inl (Or.inr ⟨hb,fun hi => hz.2 (Or.inl ⟨hi,fun hx => he (interior_subset hx)⟩)⟩)

structure SweepShape (F G : ℝ → ℝ → Set ℂ) (m : ℝ) (both : Bool) : Prop where
  first : Resize F
  second : Resize G
  flanks : ∀ q, Gap 1 q → Flanks 1 q m (F 1 q) (G 1 q)
  path : ∀ q, Gap 1 q → Track 1 q m both (F 1 q ∩ G 1 q)
  contact : ∀ q, Gap 1 q → ContactPair (F 1 q) (G 1 q)

namespace SweepShape

variable (w : SweepShape F G m both) (hc : c.Good m) {u v : ℝ}

def board (hu : u ∈ Icc (c.l:ℝ) c.u) : Board := by
  obtain ⟨hq,hp,hs,hf,_⟩ := hc.2 u hu
  have h := unit_range hq
  have hl := w.flanks u h.toGap
  have hd := hf h hl
  exact trackBoard h hl (w.path u h.toGap) (sdiff_subset_sdiff_right subset_closure)
    (sdiff_subset_sdiff_right subset_closure) hd.1 hd.2 hp hs

theorem thresholds (hu : u ∈ Icc (c.l:ℝ) c.u) :
    ((w.board hc hu).trimmed (c.width u)).Bend (c.low u) (c.high u) ∧
      c.high u < c.width u ∧ c.width u < 2*(w.board hc hu).ρ := by
  obtain ⟨_,_,_,_,ha,hb,hh,hz⟩ := hc.2 u hu
  exact ⟨⟨ha,hb,hh⟩,hz⟩

def line (hu : u ∈ Icc (c.l:ℝ) c.u) :=
  ((w.board hc hu).trimmed (c.width u)).flex (w.thresholds hc hu).1

theorem valid (hu : u ∈ Icc (c.l:ℝ) c.u) : (w.line hc hu).Valid :=
  (w.board hc hu).trimmed_flex_valid (w.thresholds hc hu).1
    (w.thresholds hc hu).2.1 (w.thresholds hc hu).2.2

theorem regions (hu : u ∈ Icc (c.l:ℝ) c.u) : (w.line hc hu).gate.Regions := by
  have h := w.contact u (unit_range (hc.2 u hu).1).toGap
  exact (w.board hc hu).trimmed_flex_regions (w.thresholds hc hu).1
    (w.thresholds hc hu).2.1 (w.thresholds hc hu).2.2 h.cover_base h.cover_left h.cover_right

theorem seam (hu : u ∈ Icc (c.l:ℝ) c.u) : CurveCover (w.line hc hu).gate.seam :=
  (w.board hc hu).seam

theorem growth (hu : u ∈ Icc (c.l:ℝ) c.u) (hv : v ∈ Icc (c.l:ℝ) c.u) (ht : u < v) :
    Board.Growth (w.board hc hu) (w.board hc hv) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change 1+u-(u+c.k) = 1+v-(v+c.k)
    ring
  · change 1-u+(u+c.k) = 1-v+(v+c.k)
    ring
  exact add_lt_add_left ht _

theorem sheet (hu : u ∈ Icc (c.l:ℝ) c.u) :
    closure (w.board hc hu).sheet = closure (F 1 u ∪ G 1 u) :=
  (w.contact u (unit_range (hc.2 u hu).1).toGap).full

theorem advance (s : State) (hs : s.Fits)
    (hu : u ∈ Icc (c.l:ℝ) c.u) (hv : v ∈ Icc (c.l:ℝ) c.u) (ht : u < v) :
    closure (s.area (w.line hc hu).gate.inner) ⊆
      interior (closure (s.area (w.line hc hv).gate.inner)) := by
  refine (w.growth hc hu hv ht).state hs (w.thresholds hc hu).1 (w.thresholds hc hv).1
    (w.thresholds hc hu).2.1 (w.thresholds hc hu).2.2 ?_ ?_ ?_ ?_
    (w.valid hc hv) (w.regions hc hv)
  · exact add_lt_add_left ht _
  · exact sub_lt_sub_left ht _
  · exact sub_lt_sub_left ht _
  rw [w.sheet hc hu,w.sheet hc hv]
  exact ((w.first.union w.second).strict 1 ht).trans
    (interior_maximal subset_closure ((w.first.union w.second).interior _ _))

def family (u : ℝ) : LineCut := by
  classical
  exact if hu : u ∈ Icc (c.l:ℝ) c.u then w.line hc hu
    else w.line hc (show (c.l:ℝ) ∈ Icc (c.l:ℝ) c.u from ⟨le_rfl,hc.1.le⟩)

theorem family_eq (hu : u ∈ Icc (c.l:ℝ) c.u) : w.family hc u = w.line hc hu := by
  simp only [family,dite_eq_left hu]

theorem family_valid (u : ℝ) (hu : u ∈ Icc (c.l:ℝ) c.u) : (w.family hc u).Valid := by
  rw [w.family_eq hc hu]
  exact w.valid hc hu

theorem family_regions (u : ℝ) (hu : u ∈ Icc (c.l:ℝ) c.u) : (w.family hc u).gate.Regions := by
  rw [w.family_eq hc hu]
  exact w.regions hc hu

theorem family_motion (s : State) (hs : s.Fits)
    (u : ℝ) (hu : u ∈ Icc (c.l:ℝ) c.u) (v : ℝ) (hv : v ∈ Icc (c.l:ℝ) c.u) (ht : u < v)
    (z : ℂ) (hz : z ∈ closure (s.area (w.family hc u).gate.inner)) :
    ((1:ℝ)/1) • z ∈ interior (closure (s.area (w.family hc v).gate.inner)) := by
  rw [w.family_eq hc hu] at hz
  rw [div_one,one_smul,w.family_eq hc hv]
  exact w.advance hc s hs hu hv ht hz

end SweepShape
end UniqueCFT.Entropy.Sweep.ArcLoop
end
