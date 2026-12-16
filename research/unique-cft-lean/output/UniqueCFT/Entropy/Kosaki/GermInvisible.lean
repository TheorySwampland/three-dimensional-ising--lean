module

public import UniqueCFT.Entropy.Kosaki.GermRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Orthogonality to increasingly many record labels implies weak
invisibility to all bulk tests. Only the closed linear span of the
limiting labels has to contain the germ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter Submodule
open scoped Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : E →ₗᵢ[ℝ] H} {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]
    {f u : ℕ → H} {K : ℝ} {x : E}

private theorem inner_zero_of_moving (hb : ∀ n, ‖f n‖ ≤ K) {v : ℕ → H} {y : H}
    (hu : Tendsto u atTop (𝓝 y)) (hv : Tendsto v atTop (𝓝 y))
    (h : Tendsto (fun n => ⟪f n, u n⟫) atTop (𝓝 0)) :
    Tendsto (fun n => ⟪f n, v n⟫) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_dist h
  have ht := (hu.dist hv).const_mul K
  rw [dist_self, mul_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
  rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))

private def invisibleSpace (J : E →ₗᵢ[ℝ] H) (f : ℕ → H) : Submodule ℝ E where
  carrier := {x | Tendsto (fun n => ⟪f n, J x⟫) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro a b (ha : Tendsto _ _ _) (hb : Tendsto _ _ _)
    simpa only [Set.mem_ofPred_eq, map_add, inner_add_right, zero_add] using ha.add hb
  smul_mem' := by
    rintro c a (ha : Tendsto _ _ _)
    simpa only [Set.mem_ofPred_eq, map_smul, real_inner_smul_right, mul_zero] using ha.const_mul c

private theorem invisible_closed (J : E →ₗᵢ[ℝ] H) (hb : ∀ n, ‖f n‖ ≤ K) :
    IsClosed (invisibleSpace J f : Set E) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  change Tendsto (fun n => ⟪f n, J x⟫) atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hK := (norm_nonneg _).trans (hb 0)
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx (ε / 2 / (K + 1)) (by positivity)
  have he : K * dist x y < ε / 2 := by
    have hh := (lt_div_iff₀' (by positivity : 0 < K + 1)).mp hd
    linarith only [hh, dist_nonneg (x := x) (y := y)]
  change Tendsto (fun n => ⟪f n, J y⟫) atTop (𝓝 0) at hy
  filter_upwards [Metric.tendsto_nhds.mp hy _ (half_pos hε)] with n hn
  have hh : dist ⟪f n, J x⟫ ⟪f n, J y⟫ < ε / 2 := by
    rw [Real.dist_eq, ← inner_sub_right, ← map_sub]
    rw [dist_eq_norm] at he
    exact ((abs_real_inner_le_norm _ _).trans (by
      rw [J.norm_map]
      exact mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))).trans_lt he
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hh hn).trans_eq (add_halves ε))

theorem GermLimit.invisible (h : GermLimit J P Q) (hb : ∀ n, ‖f n‖ ≤ K)
    (hf : ∀ n, f n ∈ Q n)
    {D : Set E} (hd : P ≤ (Submodule.span ℝ D).topologicalClosure)
    (ht : ∀ b ∈ D, ∃ v : ℕ → H, Tendsto v atTop (𝓝 (J b)) ∧
      Tendsto (fun n => ⟪f n, v n⟫) atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 (J x))) :
    Tendsto (fun n => ⟪f n, u n⟫) atTop (𝓝 0) := by
  have hin : Submodule.span ℝ D ≤ invisibleSpace J f := by
    apply Submodule.span_le.mpr
    intro b hD
    obtain ⟨v, hv, he⟩ := ht b hD
    exact inner_zero_of_moving hb hv tendsto_const_nhds he
  have hi : P ≤ invisibleSpace J f :=
    hd.trans (Submodule.topologicalClosure_minimal _ hin (invisible_closed J hb))
  have hzero : Tendsto (fun n => ⟪f n, J (P.starProjection x)⟫) atTop (𝓝 0) :=
    hi (P.starProjection_apply_mem x)
  refine (inner_zero_of_moving hb tendsto_const_nhds (h hu) hzero).congr fun n => ?_
  rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr (hf n)]

end UniqueCFT.Entropy.Kosaki
end
