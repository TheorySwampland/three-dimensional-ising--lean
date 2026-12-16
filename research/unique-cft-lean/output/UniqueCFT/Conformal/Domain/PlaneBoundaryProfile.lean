module

public import UniqueCFT.Conformal.Domain.PlaneTrace

/-! A one-sided time profile can be applied to any observable that is
continuous near zero. No upper bound on the height of the mollifier
is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane.Profile

open QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Filter Set Metric
open scoped Topology

variable (p : Profile) {b : ℝ}

theorem eventually_support {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∀ᶠ k in atTop, ∀ t ∈ tsupport (p.ρ k), P t := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [HeatField.scale_tendsto.eventually (gt_mem_nhds hε)] with k hk
  intro t ht
  have hs := p.support k ht
  apply hb
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
  exact hs.2.trans hk

theorem support_layer_in_gap {g : RealTest} {k : ℕ} {f : RealTest} {s : ℝ}
    (hg : ∀ x, g x = p.ρ k (x 0) * f (x + (s - x 0) • time))
    (hb : HeatField.scale k ≤ b) :
    ∀ x ∈ tsupport (g : Point 2 → ℝ), x 0 ∈ Ioo 0 b := by
  have hs : tsupport (g : Point 2 → ℝ) ⊆ (fun x : Point 2 => x 0) ⁻¹' tsupport (p.ρ k) := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_apply 0))
    intro x hx
    apply subset_closure
    intro hz
    apply hx
    rw [hg, show p.ρ k (x 0) = 0 from hz, zero_mul]
  exact fun _ hx => Ioo_subset_Ioo le_rfl hb (p.support k (hs hx))

theorem weighted_continuous {E : Type*} [TopologicalSpace E] [Zero E]
    [SMulWithZero ℝ E] [ContinuousSMul ℝ E] {G : ℝ → E} {k : ℕ}
    (h : ∀ x ∈ tsupport (p.ρ k), ContinuousAt G x) :
    Continuous (fun t => p.ρ k t • G t) :=
  continuous_of_tsupport fun x hx =>
    ((p.smooth k).continuous.continuousAt).smul (h x (tsupport_smul_subset_left _ _ hx))

theorem scalar_limit {G : ℝ → ℂ} (h : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt G t) :
    Tendsto (fun k => ∫ t, p.ρ k t • G t) atTop (𝓝 (G 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), dist (G t) (G 0) < ε/2 :=
    (h.self_of_nhds.tendsto).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [p.eventually_support h, p.eventually_support ht] with k hc hd
  have hi : Integrable (p.ρ k) := (p.smooth k).continuous.integrable_of_hasCompactSupport (p.compact k)
  have hk : HasCompactSupport (fun t => p.ρ k t • G t) := (p.compact k).smul_right
  have hj : Integrable (fun t => p.ρ k t • G t) := (p.weighted_continuous hc).integrable_of_hasCompactSupport hk
  have he : (∫ t, p.ρ k t • G 0) = G 0 := by rw [integral_smul_const, p.mass, one_smul]
  rw [dist_eq_norm]
  conv_lhs => rhs; rw [← he]
  rw [← integral_sub hj (hi.smul_const _)]
  refine (norm_integral_le_of_norm_le (hi.mul_const (ε/2)) ?_).trans_lt ?_
  · refine .of_forall fun t => ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (p.nonneg k t)]
    by_cases ht : p.ρ k t = 0
    · simp [ht]
    · exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hd t (subset_closure ht)).le)
        (p.nonneg k t)
  · rw [integral_mul_const, p.mass, one_mul]
    exact half_lt_self hε

end UniqueCFT.Diamond.Domain.Magnetic.Plane.Profile
end
