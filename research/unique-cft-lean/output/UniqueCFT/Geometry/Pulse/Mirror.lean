module

public import UniqueCFT.Geometry.Pulse.Arm

/-! Reversing both light coordinates preserves the central disk and
the side labels, and reverses the sign of every pulse. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Filter
open scoped Topology

variable {R L : ℝ} {right : Bool} {p : Point} {b c : ℝ → ℝ}

private theorem neg_mem {u : ℝ} (h : u ∈ Icc (-R) R) : -u ∈ Icc (-R) R :=
  ⟨neg_le_neg h.2, neg_le.mp h.1⟩

private theorem reflect_test
    (h : ∀ u ∈ Icc (-R) R, spacelike p (rim R right u)) :
    ∀ u ∈ Icc (-R) R, spacelike (reflect p) (rim R right u) := by
  intro u hu
  simpa only [reflect_rim,neg_neg] using
    (reflect_spacelike _ _).mpr (h _ (neg_mem hu))

private theorem reflect_raw (hp : p ∈ rawArm R L right b c) :
    reflect p ∈ rawArm R L right (-b) (-c) := by
  obtain ⟨⟨hu,hx,h₀⟩,he,ht⟩ := hp
  refine ⟨⟨by simpa [reflect], by simpa [reflect], reflect_test h₀⟩, ?_, ?_⟩
  · simpa [reflect]
  · intro z hz
    simpa only [reflect_cap, neg_neg, Pi.neg_apply] using
      (reflect_spacelike _ _).mpr (ht _ (boundary_neg hz))

theorem reflect_mem_arm (hp : p ∈ arm R L right b c) :
    reflect p ∈ arm R L right (-b) (-c) := by
  have ho : IsOpen (reflect ⁻¹' arm R L right b c) :=
    (isOpen_arm _ _ _ _ _).preimage continuous_reflect
  refine interior_maximal (t := reflect ⁻¹' arm R L right b c) ?_ ho ?_
  · intro y hy
    simpa only [reflect_twice] using reflect_raw (show reflect y ∈ rawArm R L right b c
      from interior_subset hy)
  · simpa [mem_preimage]

theorem reflect_arm (R L : ℝ) (right : Bool) (b c : ℝ → ℝ) :
    reflect '' arm R L right b c = arm R L right (-b) (-c) := by
  refine Set.Subset.antisymm (image_subset_iff.mpr fun _ h => reflect_mem_arm h) ?_
  intro p hp
  exact ⟨_, by simpa only [neg_neg] using reflect_mem_arm hp, reflect_twice p⟩

theorem reflect_pulseArm (R L h τ k : ℝ) (right : Bool) :
    reflect '' pulseArm R L h τ k right = pulseArm R L h τ (-k) right := by
  have hb : bend h τ (-k) = -bend h τ k := funext (bend_neg h τ k)
  have hc : drift h τ (-k) = -drift h τ k := funext (drift_neg h τ k)
  rw [pulseArm, pulseArm, hb, hc, reflect_arm]

theorem reflect_mem_disk (hp : p ∈ disk R) : reflect p ∈ disk R := by
  have ho : IsOpen (reflect ⁻¹' disk R) := (isOpen_disk _).preimage continuous_reflect
  refine interior_maximal (t := reflect ⁻¹' disk R) ?_ ho ?_
  · intro y hy
    have hy' : reflect y ∈ disk R := hy
    obtain ⟨hu,hx,ht⟩ := interior_subset hy'
    refine ⟨by simpa [reflect] using hu, by simpa [reflect] using hx, fun side => ?_⟩
    simpa only [reflect_twice] using reflect_test (ht side)
  · simpa [mem_preimage]

theorem reflect_disk (R : ℝ) : reflect '' disk R = disk R := by
  refine Set.Subset.antisymm (image_subset_iff.mpr fun _ h => reflect_mem_disk h) ?_
  exact fun p hp => ⟨_, reflect_mem_disk hp, reflect_twice p⟩

end UniqueCFT.Geometry.Pulse
end
