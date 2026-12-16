module

public import UniqueCFT.Analysis.Modular.Inclusion.Maximum
import Mathlib.Tactic.Linarith

/-!
# From two local boundary limits to a strong strip limit

The weight kills large real parts uniformly in the approximation
index. The strip maximum principle then gives a uniformly Cauchy
sequence on the full closed strip.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Complex Filter Borchers
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℕ → ℂ → E} {C : ℝ} {u v : ℝ → E}

private theorem edge_bound (hb : ∀ n, ∀ z ∈ strip, ‖f n z‖ ≤ C)
    (p : ℝ → ℂ) (hp : ∀ t, p t ∈ strip) (hr : ∀ t, (p t).re = t)
    (hu : TendstoLocallyUniformly (fun n t => f n (p t)) u atTop)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ t,
      ‖damp (p t) • (f m (p t) - f n (p t))‖ ≤ ε := by
  obtain ⟨R, hR⟩ := damp_tail (C + C) he
  have h := tendstoLocallyUniformly_iff_forall_isCompact.mp hu (Set.Icc (-R) R) isCompact_Icc
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp h.uniformCauchySeqOn
    (ε / Real.exp (π^2)) (div_pos he (Real.exp_pos _))
  refine ⟨N, fun m hm n hn t => ?_⟩
  rw [norm_smul]
  rcases le_or_gt |t| R with ht | ht
  · have hh := hN m hm n hn t (abs_le.mp ht)
    rw [dist_eq_norm] at hh
    exact (mul_le_mul_of_nonneg_right (damp_le (hp t)) (norm_nonneg _)).trans
      ((lt_div_iff₀' (Real.exp_pos _)).mp hh).le
  · have hh := hR (p t) (hp t) (by rwa [hr])
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hb m _ (hp t)) (hb n _ (hp t)))) (norm_nonneg _)).trans hh.le

theorem damped_cauchy (hd : ∀ n, Differentiable ℂ (f n))
    (hb : ∀ n, ∀ z ∈ strip, ‖f n z‖ ≤ C)
    (hl : TendstoLocallyUniformly (fun n (t : ℝ) => f n t) u atTop)
    (hu : TendstoLocallyUniformly (fun n (t : ℝ) => f n (t + π * I)) v atTop) :
    UniformCauchySeqOn (fun n z => damp z • f n z) atTop strip := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨L,hL⟩ := edge_bound hb (fun t => t) base_point (fun _ => rfl) hl (half_pos hε)
  obtain ⟨U,hU⟩ := edge_bound hb (fun t => t + π * I) top_point (fun _ => by simp) hu (half_pos hε)
  refine ⟨max L U, fun m hm n hn z hz => ?_⟩
  rw [dist_eq_norm, ← smul_sub]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply strip_bound (damp_diff.smul ((hd m).sub (hd n))) _
    (hL m (le_of_max_le_left hm) n (le_of_max_le_left hn))
    (hU m (le_of_max_le_right hm) n (le_of_max_le_right hn)) hz
  refine ⟨Real.exp (π^2) * (C+C), fun w hw => ?_⟩
  change ‖damp w • (f m w - f n w)‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul (damp_le hw) ((norm_sub_le _ _).trans (add_le_add (hb m w hw) (hb n w hw)))
    (norm_nonneg _) (Real.exp_pos _).le

variable [CompleteSpace E]

def extension (f : ℕ → ℂ → E) (z : ℂ) : E :=
  (damp z)⁻¹ • limUnder atTop (fun n => damp z • f n z)

theorem strip_limit (hc : UniformCauchySeqOn (fun n z => damp z • f n z) atTop strip) :
    (∀ z ∈ strip, Tendsto (fun n => f n z) atTop (𝓝 (extension f z))) ∧
    TendstoUniformlyOn (fun n z => damp z • f n z)
      (fun z => limUnder atTop (fun n => damp z • f n z)) atTop strip := by
  have ht (z) (hz : z ∈ strip) := tendsto_nhds_limUnder
    (cauchySeq_tendsto_of_complete (hc.cauchySeq hz))
  refine ⟨fun z hz => ?_, hc.tendstoUniformlyOn_of_tendsto ht⟩
  simpa only [extension, inv_smul_smul₀ (damp_ne z)] using (ht z hz).const_smul (damp z)⁻¹

theorem strip_analytic (hd : ∀ n, Differentiable ℂ (f n))
    (hc : UniformCauchySeqOn (fun n z => damp z • f n z) atTop strip) :
    DifferentiableOn ℂ (extension f) interior ∧ ContinuousOn (extension f) strip := by
  have hs := (strip_limit hc).2
  have h₁ := ((hs.mono (interior_le.trans punctured_le)).tendstoLocallyUniformlyOn).differentiableOn
    (Eventually.of_forall fun n => (damp_diff.smul (hd n)).differentiableOn) interior_open
  have h₂ := hs.continuousOn (Frequently.of_forall fun n =>
    (damp_diff.smul (hd n)).continuous.continuousOn)
  exact ⟨(damp_diff.inv damp_ne).differentiableOn.smul h₁,
    (damp_diff.inv damp_ne).continuous.continuousOn.smul h₂⟩

end UniqueCFT.Modular.Inclusion
end
