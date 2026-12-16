module

public import UniqueCFT.Geometry.Pulse.Arm
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FunProp

/-! Compact stability of both end caps and both side curves. A local
error in either frame coordinate is allowed to depend on the position
along the sweep. It suffices to test all constant perturbations, then
choose the perturbation separately at each boundary point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Filter
open scoped Topology

/-- Length followed by errors in the two accumulated coordinates. -/
abbrev Parameters := ℝ × ℝ × ℝ

def perturbed (R k : ℝ) (right : Bool) (d : Parameters) : Set Point :=
  rawArm R d.1 right (fun a => k*a + d.2.1) (fun a => k*a^2 + d.2.2)

variable {R L k : ℝ} {right : Bool} {p : Point} {K : Set Point}

private theorem open_lt {X : Type} [TopologicalSpace X] {x : X} {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hx : f x < g x) :
    ∀ᶠ y in 𝓝 x, f y < g y := (isOpen_lt hf hg).eventually_mem hx

theorem eventually_perturbed (hp : p ∈ constantArm R L k right) :
    ∀ᶠ x : Parameters × Point in 𝓝 ((L,0,0), p), x.2 ∈ perturbed R k right x.1 := by
  have h₀ : p ∈ perturbed R k right (L,0,0) := by
    simpa only [perturbed, add_zero] using!
      (show p ∈ rawArm R L right (fun a => k*a) (fun a => k*a^2) from interior_subset hp)
  have hv : ∀ᶠ x : Parameters × Point in 𝓝 ((L,0,0),p), outside R right x.2 := by
    have h : ∀ᶠ y in 𝓝 p, y ∈ rawArm R L right (fun a => k*a) (fun a => k*a^2) :=
      mem_interior_iff_mem_nhds.mp hp
    exact (continuous_snd.tendsto _).eventually (h.mono fun _ hy => hy.1)
  refine hv.and (Filter.Eventually.and ?_ ?_)
  · refine open_lt ?_ ?_ h₀.2.1 <;> fun_prop
  · apply (isCompact_boundary R).eventually_forall_of_forall_eventually
    intro z hz
    unfold spacelike
    refine open_lt continuous_const ?_ (h₀.2.2 z hz)
    unfold cap
    fun_prop

/-- The same neighborhood of the frame data is valid on an open
neighborhood of the whole compact test. -/
theorem uniform_perturbation (hK : IsCompact K) (hi : K ⊆ constantArm R L k right) :
    ∃ U ∈ 𝓝 (L, (0 : ℝ), (0 : ℝ)), ∃ V ∈ 𝓝ˢ K,
      ∀ d ∈ U, V ⊆ perturbed R k right d := by
  let S : Set (Parameters × Point) := {x | x.2 ∈ perturbed R k right x.1}
  have hS : S ∈ (𝓝 (L,0,0)) ×ˢ (𝓝ˢ K) := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro p hp
    rw [← nhds_prod_eq]
    exact eventually_perturbed (hi hp)
  obtain ⟨U, hU, V, hV, he⟩ := Filter.mem_prod_iff.mp hS
  exact ⟨U, hU, V, hV, fun d hd y hy => he (show (d,y) ∈ U ×ˢ V from ⟨hd,hy⟩)⟩

/-- The actual errors may vary with the sweep parameter. -/
theorem mem_of_perturbation {U : Set Parameters} {b c : ℝ → ℝ}
    (hp : ∀ d ∈ U, p ∈ perturbed R k right d)
    (hbc : ∀ a, (L, b a - k*a, c a - k*a^2) ∈ U) : p ∈ rawArm R L right b c := by
  have hend := hp _ (hbc L)
  refine ⟨hend.1, ?_, ?_⟩
  · simpa only [add_sub_cancel] using! hend.2.1
  · intro z hz
    simpa only [add_sub_cancel] using! (hp _ (hbc (z.2 * L))).2.2 z hz

end UniqueCFT.Geometry.Pulse
end
