module

public import UniqueCFT.Geometry.Pulse.SeamSlice
import Mathlib.Tactic.Linarith

/-!
# Separating the two sides of a seam on the tilted slice

For a point in either open wedge, every causal contact on a slice
containing the seam is on that same side. The slice itself is described
in another inertial frame.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

/-- The causal shadow of each point of V remains in V. -/
def Slice.Stays (f : Slice) (V : Set Point) : Prop :=
  ∀ p ∈ V, ∀ q ∈ f.graph, ¬ spacelike p q → q ∈ V

namespace Rails

variable {a L : ℝ} {s : Rails a L} {p q : Point}

theorem spacelike_first (hp : p ∈ s.upper) (x : ℝ) : spacelike p (0,x,s.g x) := by
  have h : reflect p ∈ region (-s.g) := hp
  have hu : 0 < -p.1 := pos_of_mem (p := reflect p) h
  have he : -s.g x < -p.2.2 + (p.2.1-x)^2 / -p.1 := lt_cover h x
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ hu] at he
  simp only [spacelike]
  linarith only [he]

theorem in_one_side (s : Rails a L) (h : ∀ x, spacelike p (0,x,s.g x)) :
    p ∈ s.upper ∨ p ∈ region s.g := by
  rcases lt_trichotomy p.1 0 with hp | hp | hp
  · exact Or.inl (mem_opposite_of_spacelike s.g_cont s.g_out hp h)
  · have hh := h p.2.1
    simp [spacelike,hp] at hh
  · exact Or.inr (mem_region_of_spacelike s.g_cont s.g_out hp h)

variable {F : Point ≃ₜ Point} {f : Slice}

private theorem tested (hF : ∀ p q, spacelike (F p) (F q) ↔ spacelike p q)
    (he : F.symm '' s.firstEdge ⊆ f.graph)
    (hp : ∀ x, spacelike (F p) (0,x,s.g x)) (hq : q ∈ f.graph) (hn : ¬spacelike p q) :
    F q ∈ s.upper ∨ F q ∈ region s.g := by
  apply s.in_one_side
  intro x
  let y : Point := (0,x,s.g x)
  have hy : F.symm y ∈ f.graph := he ⟨y,⟨x,rfl⟩,rfl⟩
  have hq' : q ≠ F.symm y := by
    rintro rfl
    apply hn
    rw [← hF, F.apply_symm_apply]
    exact hp x
  have hh := (hF _ _).mpr (f.separate hq hy hq')
  rw [F.apply_symm_apply] at hh
  exact hh

theorem stays (hF : ∀ p q, spacelike (F p) (F q) ↔ spacelike p q)
    (he : F.symm '' s.firstEdge ⊆ f.graph) :
    f.Stays (F ⁻¹' s.upper) ∧ f.Stays (F ⁻¹' region s.g) := by
  constructor
  · intro p hp q hq hn
    rcases tested hF he (spacelike_first (s := s) (p := F p) hp) hq hn with h | h
    · exact h
    exact (hn ((hF p q).mp (space_symm (spacelike_opposite h hp)))).elim
  · intro p hp q hq hn
    rcases tested hF he (spacelike_upper (s := s) (q := F p) hp) hq hn with h | h
    · exact (hn ((hF p q).mp (spacelike_opposite hp h))).elim
    exact h

end Rails
end UniqueCFT.Geometry.Pulse
end
