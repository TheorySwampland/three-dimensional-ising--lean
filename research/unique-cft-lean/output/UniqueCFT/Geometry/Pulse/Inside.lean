module

public import UniqueCFT.Geometry.Pulse.Envelope

/-! Any compact test in a constant-speed arm eventually lies in the
corresponding pulse arm. The endpoint lengths can approach the target
from either side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Filter Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {R L k τ : ℝ}
    {h t : ι → ℝ} {right : Bool} {K : Set Point}

/-- Uniform convergence of the two accumulated frame coordinates,
with the length treated as an additional parameter. -/
theorem eventually_parameters (k : ℝ) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2)
    (hh : Tendsto h l (𝓝[>] 0)) (ht : Tendsto t l (𝓝 L))
    {U : Set Parameters} (hU : U ∈ 𝓝 (L,0,0)) :
    ∀ᶠ n in l, ∀ a : ℝ, (t n, bend (h n) τ k a - mean τ k * a,
      drift (h n) τ k a - mean τ k * a^2) ∈ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨hz, hp⟩ := tendsto_nhdsWithin_iff.mp hh
  have h₁ : Tendsto (fun n => |k| * h n) l (𝓝 0) := by simpa using hz.const_mul |k|
  have h₂ : Tendsto (fun n => |k| * h n ^ 2) l (𝓝 0) := by
    simpa using (hz.pow 2).const_mul |k|
  filter_upwards [hp, ht.eventually (Metric.ball_mem_nhds _ hε),
    h₁.eventually (gt_mem_nhds hε), h₂.eventually (gt_mem_nhds hε)] with n hn hl hb hc
  intro a
  apply hsub
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs]
  exact ⟨hl, (bend_error k a hn hτ hτ').trans_lt hb, (drift_error k a hn hτ hτ').trans_lt hc⟩

theorem compact_inside (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2)
    (hh : Tendsto h l (𝓝[>] 0)) (ht : Tendsto t l (𝓝 L))
    (hK : IsCompact K) (hi : K ⊆ constantArm R L (mean τ k) right) :
    ∀ᶠ n in l, K ⊆ pulseArm R (t n) (h n) τ k right := by
  obtain ⟨U,hU,V,hV,he⟩ := uniform_perturbation hK hi
  filter_upwards [eventually_parameters k hτ hτ' hh ht hU] with n hn
  exact (subset_interior_iff_mem_nhdsSet.mpr hV).trans
    (interior_mono fun _ hp => mem_of_perturbation (fun d hd => he d hd hp) hn)

end UniqueCFT.Geometry.Pulse
end
