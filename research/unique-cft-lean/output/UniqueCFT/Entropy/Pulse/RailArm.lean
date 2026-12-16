module

public import UniqueCFT.Entropy.Pulse.RailProfile
public import UniqueCFT.Entropy.Pulse.PathArm
public import UniqueCFT.Geometry.Pulse.RailEnd
import Mathlib.Tactic.Linarith

/-! Each point in a balanced sweep is spacelike to the entire pair
of physical rail profiles, including their flat continuations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Speed

open Geometry.Pulse Geometry.Wedge PulseWord Set

variable {R h τ k : ℝ} (s : Speed R h τ k) {w : Path} {p : Point}

include s in
theorem ends (hw : Path.Straight w) {a : ℝ} (hx : a ∉ Ioo 0 (duration h w)) :
    pathBend h τ k w a = 0 ∧ pathDrift h τ k w a = 0 := by
  have hs := (mul_pos s.shoulder s.step).le
  rcases le_or_gt a 0 with h | h
  · exact before k w s.step s.shoulder s.short (h.trans hs)
  have hl := le_of_not_gt (fun he => hx ⟨h,he⟩)
  obtain ⟨m,hm⟩ := hw
  simpa [endBend, endDrift, Path.coords, hm, Path.horizontal] using
    after k w s.step s.shoulder s.short ((sub_le_self _ hs).trans hl)

include s in
theorem spacelike_edge (hw : Path.Straight w) (hp : p ∈ pathArm R h τ k true w)
    (a u : ℝ) (hu : u = R ∨ u = -R) :
    spacelike p (cap R true a (pathBend h τ k w a) (pathDrift h τ k w a) u) := by
  have he : p ∈ rawArm R (duration h w) true (pathBend h τ k w) (pathDrift h τ k w) :=
    interior_subset hp
  by_cases ha : a ∈ Ioo 0 (duration h w)
  · have hd := ha.1.trans ha.2
    have hz : (u, a / duration h w) ∈ boundary R := by
      refine Or.inr ⟨?_, div_nonneg ha.1.le hd.le, (div_le_one hd).mpr ha.2.le⟩
      exact hu.symm
    simpa only [div_mul_cancel₀ _ hd.ne'] using he.2.2 _ hz
  obtain ⟨hb,hc⟩ := s.ends hw ha
  obtain ⟨hb',hc'⟩ := s.ends hw (a := duration h w) (fun h => (lt_irrefl _) h.2)
  have hu' : width R u = 0 := by rcases hu with rfl | rfl <;> simp
  simpa [cap,hb,hc,hu'] using spacelike_flat_ends he hb' hc' ha u hu

theorem edge_upper (w : Path) (a : ℝ) :
    railFrame R (cap R true a (pathBend h τ k w a) (pathDrift h τ k w a) R) =
      (0,s.top w a,s.upperProfile w (s.top w a)) := by
  rw [railFrame_upper, upperProfile_top, top_apply]

theorem edge_lower (w : Path) (a : ℝ) :
    railFrame R (cap R true a (pathBend h τ k w a) (pathDrift h τ k w a) (-R)) =
      (2*R,s.bottom w a,s.lowerProfile w (s.bottom w a)) := by
  rw [railFrame_lower, lowerProfile_bottom, bottom_apply]

theorem spacelike_upper (hw : Path.Straight w) (hp : p ∈ pathArm R h τ k true w)
    (x : ℝ) : spacelike (railFrame R p) (0,x,(s.rails hw).g x) := by
  obtain ⟨a,rfl⟩ := (s.top w).surjective x
  have he := (spacelike_railFrame R _ _).mpr (s.spacelike_edge hw hp a R (.inl rfl))
  rw [s.edge_upper] at he
  exact he

theorem spacelike_lower (hw : Path.Straight w) (hp : p ∈ pathArm R h τ k true w)
    (x : ℝ) : spacelike (railFrame R p) (2*R,x,(s.rails hw).k x) := by
  obtain ⟨a,rfl⟩ := (s.bottom w).surjective x
  have he := (spacelike_railFrame R _ _).mpr (s.spacelike_edge hw hp a (-R) (.inr rfl))
  rw [s.edge_lower] at he
  exact he

end UniqueCFT.Entropy.Pulse.Speed
end
