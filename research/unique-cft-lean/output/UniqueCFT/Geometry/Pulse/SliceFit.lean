module

public import UniqueCFT.Geometry.Pulse.SlicePatch
public import UniqueCFT.Geometry.Pulse.SliceCausal
import Mathlib.Tactic.Linarith

/-!
# A graph adapted to a planar development

Inside the planar development one may prescribe a closed part of a
strictly spacelike graph at bounded times. Given a compact subset of
the development, a new graph agrees on the prescribed part and every
causal contact from the compact subset remains inside the development.
Only a compact part of the exterior plane has to be kept at time zero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Metric Set

variable {E K : Set Point} {B : Set ℂ} {M : ℝ}

private theorem reach {p q : Point} {z : ℂ} (hpq : ¬spacelike p q) (hz : z ∈ shadow q) :
    ‖z‖ ≤ ‖position p‖ + |time p| + 2 * |time q| := by
  have h₁ := norm_le_norm_sub_add z (position p)
  have h₂ := dist_triangle z (position q) (position p)
  rw [← dist_eq_norm] at h₁
  rw [spacelike_dist, not_lt, dist_comm] at hpq
  linarith only [h₁,h₂,hpq,abs_sub (time p) (time q),
    (show dist z (position q) ≤ |time q| from hz)]

theorem fit (f : Slice) (he : E ⊆ f.graph) (hc : IsClosed E) (hM : 0 ≤ M)
    (ht : ∀ p ∈ E, |time p| ≤ M) (ho : IsOpen B) (ha : E ⊆ develop B)
    (hk : IsCompact K) (hi : K ⊆ develop B) :
    ∃ g : Slice, E ⊆ g.graph ∧
      {q ∈ g.graph | ∃ p ∈ K, ¬spacelike p q} ⊆ develop B := by
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn
    (continuous_position.norm.add continuous_time.abs).continuousOn
  let T := closedBall (0 : ℂ) (R + 2*M) \ B
  have hT : IsCompact T := (isCompact_closedBall _ _).diff ho
  have hs : ∀ p ∈ E, ∀ z ∈ T, spacelike p (plane z) := by
    intro p hp z hz
    exact of_not_not fun hn => hz.2 (ha hp (mem_shadow.mpr hn))
  obtain ⟨g,hg,hw,hb⟩ := f.patch_zero he hc hM ht hT hs
  refine ⟨g,hg,?_⟩
  rintro q ⟨hq,p,hp,hpq⟩ z hz
  by_contra hn
  have hv : |time q| ≤ M := by rw [← hq]; exact hb _
  have hu : ‖position p‖ + |time p| ≤ R :=
    (le_abs_self _).trans (hR p hp)
  have hz' : z ∈ T := ⟨mem_closedBall.mpr (by
    rw [dist_zero_right]
    linarith only [reach hpq hz,hv,hu]),hn⟩
  have heq : q = plane z :=
    of_not_not fun h => mem_shadow.mp hz (g.separate hq (hw ⟨_,hz',rfl⟩) h)
  rw [heq] at hpq
  exact hn (hi hp (mem_shadow.mpr hpq))

end UniqueCFT.Geometry.Pulse.Slice
end
