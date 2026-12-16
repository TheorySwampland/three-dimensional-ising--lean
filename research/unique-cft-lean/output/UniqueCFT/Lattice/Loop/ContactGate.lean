module

public import UniqueCFT.Entropy.Curve.Gate
public import UniqueCFT.Lattice.Loop.ContactCover
import Mathlib.Tactic.Linarith

/-!
Split the remaining condition by a line and cut each wing transversely
in the strip between five quarters and three halves of the local radius.
The guard consists of the exterior part of an open neighborhood of the
cut. The required distances then follow from the single signed coordinate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric

def orient (i : Bool) (x : ℝ) := if i then -x else x

theorem orient_not (i : Bool) (x : ℝ) : orient (!i) x = -orient i x := by
  cases i <;> simp [orient]

theorem abs_orient (i : Bool) (x : ℝ) : |orient i x| = |x| := by
  cases i <;> simp [orient]

theorem orient_dist (i : Bool) (x y : ℝ) :
    |orient i x - orient i y| = |x-y| := by
  cases i
  · rfl
  simp only [orient,ite_true,neg_sub_neg,abs_sub_comm]

/-- Data for a line cut. The components of the reconstruction are
indexed in their order of use, independently of their placement. -/
structure LineCut where
  B : Set ℂ
  U : Set ℂ
  V : Set ℂ
  hole : Set ℂ
  x : ℂ → ℝ
  count : ℕ
  base : ℕ → Set ℂ
  piece : Bool → ℕ → Set ℂ
  seam : Set ℂ
  ρ : ℝ
  δ : ℝ
  R : ℝ
  positive : 0 < δ
  radius : 0 < R
  small : 32 * δ ≤ ρ
  lip : ∀ z w, |x z - x w| ≤ dist z w

namespace LineCut

variable (p : LineCut)

def support := p.U ∪ p.V ∪ (p.B \ p.hole)
def joint := collect p.base p.count
def ends (i : Bool) := collect (p.piece i) p.count
def coord (i : Bool) (z : ℂ) := orient i (p.x z)
def wing (i : Bool) := {z | z ∈ p.support ∧ z ∉ p.joint ∧ 0 < p.coord i z}
def keep (i : Bool) := {z ∈ p.wing i | p.coord i z ≤ 3*p.ρ/2}
def cut (i : Bool) := {z ∈ p.keep i | 5*p.ρ/4 ≤ p.coord i z}
def unionWing := p.wing false ∪ p.wing true ∪ p.joint
def cover (i : Bool) : CutCover (p.cut i ∩ closedBall 0 p.R) p.δ :=
  Classical.choice (exists_cutCover (isBounded_closedBall.subset inter_subset_right) p.positive)

def guard (i : Bool) := (p.cover i).region \ p.unionWing

theorem guard_close (i : Bool) : p.guard i ⊆ thickening (2*p.δ) (p.cut i) := by
  intro z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp ((p.cover i).outer hz.1)
  exact mem_thickening_iff.mpr ⟨w,hw.1,hd⟩

def gate : Gate where
  count := p.count
  base := p.base
  piece := p.piece
  hole := p.hole
  wing := p.wing
  keep := p.keep
  guard := p.guard
  cut := p.cut
  seam := p.seam
  δ := p.δ
  R := p.R
  positive := p.positive
  radius := p.radius

structure Valid : Prop where
  bound : ∀ z ∈ p.support, ‖z‖ + 2*p.δ ≤ p.R
  inlet : ∀ z ∈ p.U, 0 < p.x z
  outlet : ∀ z ∈ p.V, p.x z < 0
  left : Disjoint p.U p.B
  right : Disjoint p.V p.B
  hole : p.hole ⊆ p.B
  deep : p.gate.separated p.hole (p.U ∪ p.B)ᶜ
  middle : p.joint ⊆ p.B \ p.hole
  narrow : ∀ z ∈ p.joint, |p.x z| ≤ p.ρ
  axis : ∀ z ∈ p.B \ p.hole, p.x z = 0 → z ∈ p.joint ∪ p.seam
  retained : ∀ i, p.keep i ⊆ p.ends i ∪ p.seam
  buffer : ∀ i, thickening (2*p.δ) (p.cut i) ⊆ p.ends i ∪ p.seam
  ends : Disjoint (p.ends false) (p.ends true)
  groups : ∀ k < p.count, p.gate.separated (p.gate.group k) (p.gate.before k)

theorem pos : 0 < p.ρ := by linarith only [p.positive,p.small]

theorem coord_not (i : Bool) (z : ℂ) : p.coord (!i) z = -p.coord i z := orient_not _ _

theorem coord_le (i : Bool) (z w : ℂ) : p.coord i z - p.coord i w ≤ dist z w := by
  apply (le_abs_self _).trans
  rw [coord,coord,orient_dist]
  exact p.lip z w

theorem opposite {i : Bool} {z : ℂ} (hz : z ∈ p.wing (!i)) : p.coord i z < 0 := by
  have hh := hz.2.2
  rwa [coord_not,neg_pos] at hh

theorem guard_side {i : Bool} {z : ℂ} (hz : z ∈ p.guard i) : p.ρ + p.δ ≤ p.coord i z := by
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp (p.guard_close i hz)
  linarith only [p.coord_le i w z,dist_comm z w,hd,hw.2,p.small,p.positive]

theorem wings : Disjoint (p.wing false) (p.wing true) := by
  exact disjoint_left.mpr fun _ hz hw => hz.2.2.not_ge (p.opposite (i := false) hw).le

theorem guards : Disjoint (p.guard false) (p.guard true) := by
  apply disjoint_left.mpr
  intro z hz hw
  have he : p.coord true z = -p.coord false z := p.coord_not false z
  linarith only [he,p.guard_side hz,p.guard_side hw,p.pos,p.positive]

variable {p} (h : p.Valid)
include h

theorem Valid.support_le {z : ℂ} (hz : z ∈ p.support) : ‖z‖ ≤ p.R := by
  linarith only [h.bound z hz,p.positive]

theorem Valid.small_coord {i : Bool} {z : ℂ} (hz : z ∈ p.wing (!i) ∪ p.joint) :
    p.coord i z ≤ p.ρ := by
  rcases hz with hw|hj
  · exact (p.opposite hw).le.trans p.pos.le
  apply (le_abs_self _).trans
  rw [coord,abs_orient]
  exact h.narrow z hj

theorem Valid.guard_free (i : Bool) :
    p.gate.separated (p.guard i) (p.wing (!i) ∪ p.joint) := by
  left
  intro z hz _
  obtain ⟨v,hv,hd⟩ := mem_thickening_iff.mp (p.guard_close i hz)
  refine ⟨?_,fun w hw _ => ?_⟩
  · change ‖z‖ ≤ p.R
    have ht := dist_triangle z v 0
    rw [dist_zero_right,dist_zero_right] at ht
    linarith only [ht,hd,h.bound _ hv.1.1.1]
  change p.δ ≤ dist z w
  linarith only [p.coord_le i z w,p.guard_side hz,h.small_coord hw]

theorem Valid.cut_free (i : Bool) :
    p.gate.separated (p.cut i) (p.guard i ∪ p.wing i)ᶜ := by
  left
  intro z hz _
  refine ⟨h.support_le hz.1.1.1,?_⟩
  intro w hw _
  change p.δ ≤ dist z w
  by_contra! hd
  have hb : z ∈ closedBall (0 : ℂ) p.R := by
    rw [mem_closedBall,dist_zero_right]
    exact h.support_le hz.1.1.1
  have ht : w ∈ (p.cover i).region := (p.cover i).inner
    (mem_thickening_iff.mpr ⟨z,⟨hz,hb⟩,(dist_comm w z).trans_lt hd⟩)
  have hv : w ∈ p.unionWing := by_contra fun hn => hw (Or.inl ⟨ht,hn⟩)
  have hs : w ∈ p.wing (!i) ∪ p.joint := by
    have hx : w ∉ p.wing i := fun hx => hw (Or.inr hx)
    rcases hv with hl|hl
    · cases i
      · exact Or.inl (hl.resolve_left hx)
      exact Or.inl (hl.resolve_right hx)
    exact Or.inr hl
  linarith only [h.small_coord hs,p.coord_le i z w,hz.2,hd,p.small,p.positive]

theorem Valid.far_free (i : Bool) :
    p.gate.separated (p.wing i \ p.keep i)
      ((p.keep i \ p.cut i) ∪ p.wing (!i) ∪ p.joint) := by
  left
  intro z hz _
  refine ⟨h.support_le hz.1.1,?_⟩
  have hs : 3*p.ρ/2 < p.coord i z := lt_of_not_ge fun hh => hz.2 ⟨hz.1,hh⟩
  intro w hw _
  change p.δ ≤ dist z w
  rw [union_assoc] at hw
  rcases hw with hw|hw
  · have he : p.coord i w < 5*p.ρ/4 := lt_of_not_ge fun hh => hw.2 ⟨hw.1,hh⟩
    linarith only [hs,he,p.small,p.positive,p.coord_le i z w]
  linarith only [hs,h.small_coord hw,p.small,p.positive,p.coord_le i z w]

theorem Valid.cuts : p.gate.Cuts ∅ := by
  refine ⟨p.wings,fun _ => disjoint_left.mpr fun _ hz => hz.2.1,
    fun _ _ hz => hz.2,p.guards,fun _ _ hz => hz.1,fun _ _ hz => hz.1,
    h.guard_free,h.cut_free,h.far_free,Or.inl (fun _ hz => hz.elim),
    disjoint_bot_left,?_,h.ends,h.groups⟩
  exact fun i => union_subset (h.retained i) ((p.guard_close i).trans (h.buffer i))

theorem Valid.opens : p.gate.Opens ∅ p.B p.U p.V := by
  refine ⟨disjoint_bot_left,h.left,h.right,h.hole,(by rw [empty_union]; exact h.deep),?_,?_,
    h.middle.trans subset_union_left,?_⟩
  · exact fun z hz => Or.inl ⟨Or.inl (Or.inl hz),
      fun hj => disjoint_left.mp h.left hz (h.middle hj).1,h.inlet z hz⟩
  · exact fun z hz => Or.inl ⟨Or.inl (Or.inr hz),
      fun hj => disjoint_left.mp h.right hz (h.middle hj).1,neg_pos.mpr (h.outlet z hz)⟩
  intro z hz
  by_cases hj : z ∈ p.joint
  · exact Or.inl (Or.inr hj)
  rcases lt_trichotomy 0 (p.x z) with hp|hp|hp
  · exact Or.inl (Or.inl (Or.inl ⟨Or.inr hz,hj,hp⟩))
  · exact Or.inr ((h.axis z hz hp.symm).resolve_left hj)
  exact Or.inl (Or.inl (Or.inr ⟨Or.inr hz,hj,neg_pos.mpr hp⟩))

end LineCut
end UniqueCFT.Entropy.Sweep.Curve
end
