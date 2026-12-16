module

public import UniqueCFT.Geometry.Pulse.FlatFrame
import Mathlib.Tactic.Ring

/-! In the chosen reference frame, any distinct affine plane cuts
out the zero set of a nontrivial real affine equation. Its spatial
part may vanish, in which case the intersection is empty. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Flat

open Set Wedge Bornology

variable {a b : Flat} (ha : ‖a.linear‖ < 1)

theorem affine_section (hne : b ≠ a) :
    ∃ x y c : ℝ, (¬ ∀ z : ℂ, x*z.re + y*z.im + c = 0) ∧
      ∀ z : ℂ, a.frame ha (plane z) ∈ b.graph ↔ x*z.re + y*z.im + c = 0 := by
  let d (z : ℂ) := b.linear 1 * (position (a.frame ha (plane z))).re +
    b.linear Complex.I * (position (a.frame ha (plane z))).im +
    b.shift - time (a.frame ha (plane z))
  let x := d 1 - d 0
  let y := d Complex.I - d 0
  have he z : a.frame ha (plane z) ∈ b.graph ↔ x*z.re + y*z.im + d 0 = 0 := by
    change b.linear (position (a.frame ha (plane z))) + b.shift = time _ ↔ _
    rw [linear_coordinates, ← sub_eq_zero]
    apply iff_of_eq
    apply congrArg (· = (0 : ℝ))
    simp only [x, y, d, frame_apply, position, time, plane, nullMove, boost,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
    ring
  refine ⟨x, y, d 0, ?_, he⟩
  intro h
  apply hne
  symm
  apply graph_injective
  rw [← a.frame_graph ha]
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact (he z).mpr (h z)

theorem bounded_section {K : Set Point} (hk : IsCompact K) :
    IsBounded ((a.frame ha ∘ plane) ⁻¹' K) := by
  refine ((hk.image (a.frame ha).symm.continuous).image continuous_position).isBounded.subset ?_
  intro z hz
  exact ⟨plane z, ⟨a.frame ha (plane z), hz, (a.frame ha).symm_apply_apply _⟩, position_plane _⟩

end UniqueCFT.Geometry.Pulse.Flat
end
