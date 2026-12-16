module

public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Offsetting a profile by a constant

Every admissible cut contains a genuine open cone. A constant shift
reduces the construction of its motion to nonnegative cuts.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Set

variable {f : Profile} {c : ℝ}

theorem Allowed.nonempty (hf : Allowed f) : (region f).Nonempty := by
  obtain ⟨_, ⟨a,z,d,ha,rfl⟩,hr⟩ := hf.upper
  apply Set.Nonempty.mono (region_anti hr)
  rw [region_parabola ha]
  have hp := inv_pos.mpr ha
  refine ⟨(a⁻¹/2,z,d+1), half_pos hp, half_lt_self hp, ?_⟩
  dsimp
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), add_sub_cancel_left, one_mul]
  linarith

theorem Allowed.offset (hf : Allowed f) :
    ∃ c : ℝ, ∃ g : Profile, Allowed g ∧ 0 ≤ g ∧ f = Wedge.const c + g := by
  obtain ⟨c,hc⟩ := hf.lower
  refine ⟨c, Wedge.const (-c)+f, (Allowed.const _).add hf, ?_, ?_⟩
  · intro x
    change 0 ≤ -c + f x
    linarith only [hc x]
  · funext x
    change f x = c + (-c + f x)
    rw [add_neg_cancel_left]

theorem vertical_continuous (c : ℝ) : Continuous (nullMove 0 0 c) := by
  unfold nullMove
  fun_prop

private theorem vertical_preimage (c : ℝ) (f : Profile) :
    nullMove 0 0 (-c) ⁻¹' region f ⊆ region (const c + f) := by
  apply interior_maximal _ ((isOpen_region f).preimage (vertical_continuous _))
  intro p hp
  have he : nullMove 0 0 (-c) p ∈ region f := hp
  refine ⟨pos_of_mem (p := nullMove 0 0 (-c) p) he, fun y => ?_⟩
  have hh := le_cover he y
  simp [cover, nullMove] at hh
  change c + f y ≤ _
  unfold cover
  linarith

theorem vertical_image (c : ℝ) (f : Profile) :
    nullMove 0 0 c '' region f = region (const c + f) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    apply vertical_preimage c
    simpa [nullMove] using hp
  · intro p hp
    refine ⟨nullMove 0 0 (-c) p, ?_, by simp [nullMove]⟩
    have he : nullMove 0 0 (-c) p ∈ region (const (-c)+(const c+f)) := by
      apply vertical_preimage (-c)
      simpa [nullMove] using hp
    rwa [show const (-c) = -const c from rfl, neg_add_cancel_left] at he

end UniqueCFT.Geometry.Wedge
end
