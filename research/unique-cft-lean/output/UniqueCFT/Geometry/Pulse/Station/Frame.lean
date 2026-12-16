module

public import UniqueCFT.Geometry.Pulse.Station.Cross

/-! The two fixed end semicircles and the two semicircles delimiting
the adjustable interval. The sides of the undeformed tube are indexed
by the whole real line, including the stationary extensions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Station

open Wedge Set

def frame (R L : ℝ) (b c : ℝ → ℝ) (x y : ℝ) :=
  (face R b c false 0 ∪ face R b c false x) ∪
    (face R b c true y ∪ face R b c true L)

def edge (R : ℝ) (b c : ℝ → ℝ) (u a : ℝ) := arc R b c true a u

variable {R L K x y a u : ℝ} {b c : ℝ → ℝ}

theorem frame_compact (R L : ℝ) (b c : ℝ → ℝ) (x y : ℝ) :
    IsCompact (frame R L b c x y) :=
  ((compact_face _ _ _ _ _).union (compact_face _ _ _ _ _)).union
    ((compact_face _ _ _ _ _).union (compact_face _ _ _ _ _))

theorem edge_arc (R : ℝ) (b c : ℝ → ℝ) (i : Bool) (a : ℝ)
    (hu : u = R ∨ u = -R) : edge R b c u a = arc R b c i a u := by
  rcases hu with rfl|rfl <;> cases i <;> simp [edge,arc,rim]

theorem frame_height {p : Point} (hp : p ∈ frame R L b c x y) :
    p.2.2 ∈ Icc (-R) R := by
  rcases hp with ((⟨_,hu,rfl⟩|⟨_,hu,rfl⟩)|(⟨_,hu,rfl⟩|⟨_,hu,rfl⟩)) <;> exact hu

theorem frame_boundary {p : Point} (hp : p ∈ frame R L b c x y)
    (hu : u = R ∨ u = -R) (he : p.2.2 = u) :
    p = edge R b c u 0 ∨ p = edge R b c u x ∨ p = edge R b c u y ∨ p = edge R b c u L := by
  rcases hp with ((⟨v,_,rfl⟩|⟨v,_,rfl⟩)|(⟨v,_,rfl⟩|⟨v,_,rfl⟩)) <;>
    change v = u at he <;> subst v
  · exact .inl (edge_arc _ _ _ _ _ hu).symm
  · exact .inr (.inl (edge_arc _ _ _ _ _ hu).symm)
  · exact .inr (.inr (.inl (edge_arc _ _ _ _ _ hu).symm))
  exact .inr (.inr (.inr (edge_arc _ _ _ _ _ hu).symm))

namespace Travel

variable (t : Travel R L K b c)

include t

theorem frame_bound (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) (hxy : x ≤ y) :
    Slice.Bound (frame R L b c x y) (frame R L b c x y) := by
  have hl := hx.1.trans hx.2
  have h₀ := left_mem_Icc.mpr hl
  have h₁ := right_mem_Icc.mpr hl
  exact ((t.parallel false h₀ h₀).union (t.parallel false hx hx) (t.parallel false h₀ hx)).union
    ((t.parallel true hy hy).union (t.parallel true h₁ h₁) (t.parallel true hy h₁))
    (((t.cross h₀ hy hy.1).union_right (t.cross h₀ h₁ hl)).union_left
      ((t.cross hx hy hxy).union_right (t.cross hx h₁ hx.2)))

theorem face_edge (i : Bool) (ha : a ∈ Icc 0 L) (hu : u = R ∨ u = -R) :
    Slice.Bound (face R b c i a) (range (edge R b c u)) := by
  apply Slice.bound_of_flat (L := L) (z := u) (compact_face _ _ _ _ _)
  · intro z hz
    obtain ⟨hb,hc⟩ := t.flat z hz
    rcases hu with rfl|rfl <;> simp [edge,arc,rim,move,hb,hc]
  intro M hm hl
  apply (t.track_bound i hm hl).mono
  · exact fun _ hp => ⟨a,⟨(neg_nonpos.mpr hm.le).trans ha.1,ha.2.trans hl.le⟩,hp⟩
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨z,hz,u,?_,(edge_arc _ _ _ _ _ hu).symm⟩
  rcases hu with rfl|rfl
  · exact right_mem_Icc.mpr (neg_le_self t.radius.le)
  exact left_mem_Icc.mpr (neg_le_self t.radius.le)

theorem frame_edge (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) (hu : u = R ∨ u = -R) :
    Slice.Bound (frame R L b c x y) (range (edge R b c u)) := by
  have hl := hx.1.trans hx.2
  exact ((t.face_edge false (left_mem_Icc.mpr hl) hu).union_left
    (t.face_edge false hx hu)).union_left
      ((t.face_edge true hy hu).union_left (t.face_edge true (right_mem_Icc.mpr hl) hu))

end Travel
end UniqueCFT.Geometry.Pulse.Station
end
