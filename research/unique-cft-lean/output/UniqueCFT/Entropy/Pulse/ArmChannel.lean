module

public import UniqueCFT.Geometry.Pulse.Adjacent
public import UniqueCFT.Entropy.Pulse.RailArm
public import UniqueCFT.Geometry.Pulse.RailChannel
public import UniqueCFT.Geometry.Pulse.RailCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The physical right arm lies in its two-rail channel and remains
spacelike to the fixed exterior tails on the horizontal plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Speed

open Geometry.Pulse Geometry.Wedge PulseWord Set

variable {R h τ k : ℝ} (s : Speed R h τ k) {w : Path} {p q : Point}

theorem arm_channel (hw : Path.Straight w) :
    railFrame R '' pathArm R h τ k true w ⊆ (s.rails hw).channel := by
  apply (s.rails hw).subset_channel (isOpen_railFrame _ (isOpen_pathArm _ _ _ _ _ _))
  · rintro _ ⟨p,hp,rfl⟩
    have hr : p ∈ rawArm R (duration h w) true (pathBend h τ k w) (pathDrift h τ k w) :=
      interior_subset hp
    have he := abs_lt.mp hr.1.1
    exact ⟨sub_pos.mpr he.2, show R-p.2.2 < 2*R by linarith only [he.1]⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact s.spacelike_upper hw hp
  · rintro _ ⟨p,hp,rfl⟩
    exact s.spacelike_lower hw hp

private theorem plane_rim (R x v : ℝ) (hx : x ≠ width R v) (u : ℝ) :
    spacelike (v,x,v) (rim R true u) := by
  apply (plane_spacelike_iff ⟨x,v⟩ (width R u) u).mpr
  exact or_iff_not_imp_left.mpr fun h => (not_not.mp h) ▸ hx

include s in
theorem spacelike_arm_tails (hw : Path.Straight w) (hp : p ∈ pathArm R h τ k true w)
    (hq : q ∈ tails (2*R) (duration h w)) : spacelike (railFrame R p) q := by
  have he : p ∈ rawArm R (duration h w) true (pathBend h τ k w) (pathDrift h τ k w) :=
    interior_subset hp
  apply spacelike_symm
  apply spacelike_of_shadow hq
  intro z hz
  let v := R - z.im
  have hu : |v| < R := abs_lt.mpr ⟨by unfold v; linarith only [hz.2.1],
    by unfold v; linarith only [hz.1]⟩
  have hf : width R v = capWidth (2*R) z.im := by
    unfold width capWidth v
    congr 1
    ring
  apply (spacelike_railFrame R _ _).mp
  rw [railFrame_twice]
  change spacelike (v,z.re,v) p
  rcases hz.2.2 with h | ht
  · have hx : z.re < width R v := by
      rw [← hf] at h
      exact h.trans_le ((neg_nonpos.mpr (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _))
    exact spacelike_symm (he.1.separate (abs_le.mp hu.le) hx (fun u _ => plane_rim R _ _ hx.ne u))
  · have hx : width R v < z.re - duration h w := by rw [hf]; linarith only [ht]
    have hs : outside R true (v, z.re - duration h w,v) :=
      ⟨hu,hx,fun u _ => plane_rim R _ _ hx.ne' u⟩
    obtain ⟨hb,hc⟩ := s.ends hw (a := duration h w) (fun h => (lt_irrefl _) h.2)
    have ha := spacelike_adjacent hs
      (show p ∈ arm R (duration h w) true (pathBend h τ k w) (pathDrift h τ k w) from hp)
    simpa [move,hb,hc] using ha

end UniqueCFT.Entropy.Pulse.Speed
end
