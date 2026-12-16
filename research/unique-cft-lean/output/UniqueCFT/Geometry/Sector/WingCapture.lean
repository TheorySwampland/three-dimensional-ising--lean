module

public import UniqueCFT.Geometry.Sector.WingLength
import Mathlib.Tactic.Linarith

/-! A single swept graph for all four choices of angular opening.
Every point of a modified arc in the projected strip lies strictly inside
one full arm, while the closed edge itself remains on the same graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge Pulse Set

variable {R L k : ℝ} {F J : Profile} {p : Point} {f : Slice}

structure Swept (R L k : ℝ) (f : Slice) : Prop where
  flat : ∀ u ∈ Icc (-R) R, ∀ x : ℝ, |x| ≤ width R u → (u,x,u) ∈ f.graph
  cap : ∀ i, capSurface R L i (fun a => k*a) (fun a => k*a^2) ⊆ f.graph

theorem Swept.rim_mem (g : Swept R L k f) {u : ℝ} (hu : u ∈ Icc (-R) R) (i : Bool) :
    rim R i u ∈ f.graph := by
  have hw : 0 ≤ width R u := Real.sqrt_nonneg _
  exact g.flat _ hu _ (by cases i <;> simp [abs_of_nonneg hw])

theorem Swept.neg (g : Swept R L k f) (hR : 0 < R) : (-R,0,-R) ∈ f.graph :=
  g.flat _ (left_mem_Icc.mpr (neg_le_self hR.le)) _ (by
    rw [abs_zero]
    exact Real.sqrt_nonneg _)

theorem Swept.closed (g : Swept R L k f) (h : Covers R L F)
    (hk : 0 < k) (hs : |k| * R < 1) (hp : CutBound R F p)
    (hq : sheet R k p) : p ∈ f.graph := by
  rcases hq with hq | hq
  · have he : p = (p.2.2,p.2.1,p.2.2) := Prod.ext hq.1 rfl
    exact he.symm ▸ g.flat _ (abs_le.mp hp.1) _ hq.2
  have hi : ∃ i, width R p.2.2 < orient i p.2.1 := by
    rcases le_total 0 p.2.1 with he | he
    · exact ⟨true,by simpa only [orient_true,abs_of_nonneg he] using hq.1⟩
    exact ⟨false,by simpa only [orient_false,abs_of_nonpos he] using hq.1⟩
  obtain ⟨i,hi⟩ := hi
  obtain ⟨a,ha,he⟩ := h.cap hk hs hp hi
  have hc := cap_sheet R k i hp.1 ha.1 hs
  have hm := g.cap i ⟨a,⟨ha.1.le,ha.2.le⟩,p.2.2,abs_le.mp hp.1,rfl⟩
  exact (sheet_unique hc (Or.inr hq) he) ▸ hm

theorem cutBound_of_domain (hp : p ∈ domain R F) : CutBound R F p :=
  ⟨hp.1.le, by linarith only [(abs_lt.mp hp.1).1], hp.2.le⟩

theorem Swept.graph (g : Swept R L k f) (h : Covers R L F)
    (hk : 0 < k) (hs : |k| * R < 1) :
    f.graph ∩ domain R F ⊆ patch R k F := by
  intro p hp
  let q : Point := (if |p.2.1| ≤ width R p.2.2 then p.2.2 else
    p.2.2 - k * (p.2.1^2 - (width R p.2.2)^2) / (1+k*p.2.2),p.2)
  have hq : sheet R k q := by
    by_cases he : |p.2.1| ≤ width R p.2.2
    · exact Or.inl ⟨ite_eq_left he,he⟩
    exact Or.inr ⟨lt_of_not_ge he,ite_eq_right he⟩
  have hg := g.closed h hk hs (p := q) (cutBound_of_domain hp.2) hq
  have he : q = p := by
    by_contra hn
    have hd := f.separate hg hp.1 hn
    simp [spacelike,q] at hd
  exact ⟨he ▸ hq,hp.2⟩

private theorem boundary_mem (g : Swept R L k f) (hR : 0 < R) (hL : 0 < L)
    {z : ℝ × ℝ} (hz : z ∈ boundary R) (i : Bool) :
    cap R i (z.2*L) (k*(z.2*L)) (k*(z.2*L)^2) z.1 ∈ f.graph := by
  have hs := boundary_fraction hz
  refine g.cap i ⟨_,⟨mul_nonneg hs.1 hL.le,mul_le_of_le_one_left hL.le hs.2⟩,z.1,?_,rfl⟩
  rcases hz with hz | hz
  · exact hz.1
  rcases hz.1 with he | he
  · exact (show z.1 = -R from he).symm ▸ left_mem_Icc.mpr (neg_le_self hR.le)
  exact (show z.1 = R from he).symm ▸ right_mem_Icc.mpr (neg_le_self hR.le)

theorem Swept.wing_subset (g : Swept R L k f) (h : Covers R L F)
    (hR : 0 < R) (hL : 0 < L) (hk : 0 < k) (hs : |k| * R < 1) (i : Bool) :
    wing R k F i ⊆ constantArm R L k i := by
  intro p hp
  have hd : p ∈ domain R F := hp.1.2
  have ho : width R p.2.2 < orient i p.2.1 := hp.2
  have hc := cutBound_of_domain hd
  have hg := g.closed h hk hs hc hp.1.1
  have hm : orient i p.2.1 < width R p.2.2 + L + k*L*p.2.2 := by
    rw [← oriented ho]
    exact h k hk hs p hc (by rwa [oriented ho])
  rw [constantArm,arm_eq_rawArm _ _ _ (by fun_prop) (by fun_prop)]
  refine ⟨⟨hd.1,ho,?_⟩,hm,?_⟩
  · intro u hu
    apply f.separate hg (g.rim_mem hu i)
    intro he
    rw [he] at ho
    simp [rim] at ho
  intro z hz
  apply f.separate hg (boundary_mem g hR hL hz i)
  intro he
  rcases hz with hz | hz
  · rw [he] at hm
    simp [Pulse.cap,show z.2 = 1 from hz.2] at hm
  have hu := hd.1
  rw [he] at hu
  simp only [Pulse.cap] at hu
  rcases hz.1 with he | he
  · rw [show z.1 = -R from he,abs_neg,abs_of_pos hR] at hu
    exact hu.false
  rw [show z.1 = R from he,abs_of_pos hR] at hu
  exact hu.false

end UniqueCFT.Geometry.Sector.Wing
end
