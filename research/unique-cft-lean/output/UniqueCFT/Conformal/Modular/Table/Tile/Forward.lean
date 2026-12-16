module

public import UniqueCFT.Conformal.Modular.Table.Tile.Seam
public import UniqueCFT.Geometry.RayCut.Crossing
public import UniqueCFT.Entropy.Pulse.RailProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The arm after an arbitrary prefix sees the full forward portion
of the upper edge, including its affine continuation past the end.
No deformation is made on this portion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Geometry.Pulse Geometry.RayCut Entropy.Pulse Entropy.PulseWord Set

variable {R h τ k a : ℝ} {p q : Path} {y : Point} (s : Speed R h τ k)

def edge (R h τ k : ℝ) (p : Path) (a : ℝ) :=
  Geometry.Pulse.cap R true a (pathBend h τ k p a) (pathDrift h τ k p a) R

include s

theorem edge_append (p q : Path) (ha : duration h p ≤ a) :
    edge R h τ k (p ++ q) a = transport h τ k p (edge R h τ k q (a - duration h p)) := by
  obtain ⟨hb,hc⟩ := after k p s.step s.shoulder s.short
    ((sub_le_self _ (mul_pos s.shoulder s.step).le).trans ha)
  simp only [edge, cap_eq_move, orient_true, transport, pathBend_append, pathDrift_append,
    hb, hc, move_comp, add_sub_cancel]
  congr 1; ring

theorem forward (hp : y ∈ pathArm R h τ k true q) (ha : 0 ≤ a) :
    spacelike y (edge R h τ k q a) := by
  have he : y ∈ rawArm R (duration h q) true (pathBend h τ k q) (pathDrift h τ k q) :=
    interior_subset hp
  have hv := abs_le.mp he.1.1.le
  have hR := s.radius
  rcases ha.eq_or_lt with heq | ha'
  · subst a
    obtain ⟨hb,hc⟩ := before k q s.step s.shoulder s.short (mul_pos s.shoulder s.step).le
    rw [edge, hb, hc, cap_eq_move, orient_true, move_zero]
    exact he.1.2.2 _ (right_mem_Icc.mpr (neg_le_self hR.le))
  let L := duration h q
  rcases le_or_gt a L with hl | hl
  · have hL : 0 < L := ha'.trans_le hl
    have hz : (R,a/L) ∈ boundary R :=
      Or.inr ⟨Or.inr rfl, div_nonneg ha hL.le, (div_le_one hL).mpr hl⟩
    simpa only [edge, show duration h q = L from rfl, div_mul_cancel₀ _ hL.ne'] using he.2.2 _ hz
  let b := endBend h τ k q
  let c := endDrift h τ k q
  let x := move (-L) (-b) (2*b*L-c) y
  have hx : move L b c x = y := move_right_inv _ _ _ _
  have hz : orient true x.2.1 < width R x.2.2 := by
    have ht := he.2.1
    rw [(trajectory_end k q s.step s.shoulder s.short).1] at ht
    simp only [x,b,L,move,orient_true] at ht ⊢
    linarith only [ht]
  have hr (v : ℝ) (hu : v ∈ Icc (-R) R) : spacelike x (rim R true v) := by
    apply (move_spacelike L b c _ _).mp
    rw [hx]
    obtain ⟨h₁,h₂⟩ := trajectory_end k q s.step s.shoulder s.short
    simpa only [one_mul, cap_eq_move, orient_true,h₁,h₂,L,b,c] using
      he.2.2 (v,1) (Or.inl ⟨hu,rfl⟩)
  let z : Point := (R,a-L,R)
  have hs (v : ℝ) (hu : v ∈ Icc (-R) R) : spacelike z (rim R true v) := by
    by_cases hv' : R = v
    · subst v
      simpa [z,spacelike,rim] using sq_pos_of_pos (sub_pos.mpr hl)
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr hv')) (sq_nonneg _)
  have hw : width R z.2.2 < orient true z.2.1 := by
    change width R R < a - L
    rwa [width_radius, sub_pos]
  have hxv : x.2.2 ∈ Icc (-R) R := hv
  have hq := spacelike_symm (rim_separates (p := z) (right_mem_Icc.mpr (neg_le_self hR.le))
    hxv hw hz hs hr)
  have ht : move L b c z = edge R h τ k q a := by
    obtain ⟨hb,hc⟩ := after k q s.step s.shoulder s.short
      ((sub_le_self _ (mul_pos s.shoulder s.step).le).trans hl.le)
    simp only [edge, Geometry.Pulse.cap, width_radius, hb, hc, z, L, b, c, move,
      orient_true, Prod.mk.injEq, and_true]
    constructor <;> ring
  simpa only [hx,ht] using (move_spacelike L b c _ _).mpr hq

theorem forward_point (hp : y ∈ onward R h τ k p q) (ha : duration h p ≤ a) :
    spacelike y (0, s.top (p++q) a, s.upperProfile (p++q) (s.top (p++q) a)) := by
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hp
  have hs : spacelike (transport h τ k p z) (edge R h τ k (p++q) a) := by
    rw [edge_append s p q ha]
    exact (transport_spacelike _ _ _ _ _ _).mpr (forward s hz (sub_nonneg.mpr ha))
  have he := (spacelike_railFrame R _ _).mpr hs
  rw [edge, railFrame_upper] at he
  rw [s.upperProfile_top, s.top_apply]
  exact he

end UniqueCFT.Modular.Table.Tile
end
