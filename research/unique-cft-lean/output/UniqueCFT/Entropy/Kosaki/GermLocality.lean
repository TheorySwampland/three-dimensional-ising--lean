module

public import UniqueCFT.Entropy.Kosaki.GermProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single remote pairing at a time suffices for the upper germ bound.
For each fixed neighborhood, take a smaller one disjoint from the chosen
remote test. No joint subsequence over all approximation accuracies or
all tests is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set Submodule
open scoped Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Approximate the single pairing against the orthogonal component of
y by a dense test. A uniform bound on the witnesses controls this change
of test, even if a different witness is chosen for every pairing. -/
theorem mem_of_dense_pairings {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {D : Set E} (hd : Dense D) {y : E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ D, ∀ ε : ℝ, 0 < ε →
      ∃ b ∈ P, ‖b‖ ≤ C ∧ |⟪a, y⟫ - ⟪a, b⟫| ≤ ε) : y ∈ P := by
  by_contra hn
  let z := y - P.starProjection y
  have hz : z ≠ 0 := sub_ne_zero.mpr (fun he => hn (he.symm ▸ P.starProjection_apply_mem y))
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
  let δ := ‖z‖ ^ 2 / (‖y‖ + C + 1)
  have hδ : 0 < δ := div_pos hp (by positivity)
  have he : (‖y‖ + C + 1) * δ = ‖z‖ ^ 2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨a, ha, hD⟩ := Metric.dense_iff.mp hd z δ hδ
  obtain ⟨b, hb, hb', hh⟩ := h a hD (δ / 2) (half_pos hδ)
  have ha' : ‖a - z‖ ≤ δ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp ha).le
  have hu := (abs_real_inner_le_norm (a - z) y).trans
    (mul_le_mul_of_nonneg_right ha' (norm_nonneg y))
  have hv := (abs_real_inner_le_norm (a - z) b).trans
    (mul_le_mul ha' hb' (norm_nonneg b) hδ.le)
  have hzb : ⟪z, b⟫ = 0 := starProjection_inner_eq_zero y b hb
  have hzy : ⟪z, y⟫ = ‖z‖ ^ 2 := by
    have hz' := starProjection_inner_eq_zero y _ (P.starProjection_apply_mem y)
    calc
      _ = ⟪z, z⟫ := by
        change _ = ⟪z, y - P.starProjection y⟫
        rw [inner_sub_right, show ⟪z, P.starProjection y⟫ = 0 from hz', sub_zero]
      _ = _ := real_inner_self_eq_norm_sq _
  rw [inner_sub_left, hzy] at hu
  rw [inner_sub_left, hzb] at hv
  linarith only [he, hδ, (abs_le.mp hu).1, (abs_le.mp hv).2, (abs_le.mp hh).2]

variable {J : E →ₗᵢ[ℝ] H} {P : Submodule ℝ E}
    {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]

/-- Strongly convergent bulk tests may be used in the weak comparison,
even if the observed vectors have no weak limit in the full coupling. -/
theorem moving_projection_pair {x a : E} {u : ℕ → H} {q : ℝ}
    (hu : Tendsto u atTop (𝓝 (J a)))
    (hq : Tendsto (fun n => ⟪J a, (Q n).starProjection (J x)⟫) atTop (𝓝 q)) :
    Tendsto (fun n => ⟪u n, (Q n).starProjection (J x)⟫) atTop (𝓝 q) := by
  apply tendsto_of_tendsto_of_dist hq
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp hu).mul_const ‖J x‖
  rw [zero_mul] at hh
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh
  rw [dist_comm, Real.dist_eq, ← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((Q n).norm_starProjection_apply_le _) (norm_nonneg _))

/-- A bounded local prediction in one neighborhood can depend on both
the chosen bulk test and the lattice index. -/
def LocalWitness (J : E →ₗᵢ[ℝ] H) (Q : ℕ → Submodule ℝ H)
    [∀ n, (Q n).HasOrthogonalProjection] (N : Submodule ℝ E) (C : ℝ) (x a : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : ℕ → H, Tendsto u atTop (𝓝 (J a)) ∧
    ∀ᶠ n in atTop, ∃ b ∈ N, ‖b‖ ≤ C ∧
      |⟪u n, (Q n).starProjection (J x)⟫ - ⟪a, b⟫| ≤ ε

theorem LocalWitness.of_moving {N : Submodule ℝ E} {C : ℝ} {x a : E}
    (h : ∀ ε : ℝ, 0 < ε → ∃ u : ℕ → H, Tendsto u atTop (𝓝 (J a)) ∧
      ∀ᶠ n in atTop, ∃ b ∈ N, ‖b‖ ≤ C ∧
        |⟪u n, (Q n).starProjection (J x)⟫ - ⟪u n, J b⟫| ≤ ε) :
    LocalWitness J Q N C x a := by
  intro ε hε
  obtain ⟨u, hu, hh⟩ := h (ε / 2) (half_pos hε)
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp hu).mul_const C
  rw [zero_mul] at he
  refine ⟨u, hu, ?_⟩
  filter_upwards [hh, he.eventually_lt_const (half_pos hε)] with n hn hs
  obtain ⟨b, hb, hb', ht⟩ := hn
  refine ⟨b, hb, hb', ?_⟩
  have hm := abs_real_inner_le_norm (u n - J a) (J b)
  rw [inner_sub_left, J.inner_map_map, J.norm_map] at hm
  have hd := hm.trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
  exact (abs_sub_le _ ⟪u n, J b⟫ _).trans (by linarith only [ht, hd, hs])

/-- Localize weak limits into the intersection of all neighborhood
subspaces. The bound C can vary with the neighborhood and the original
input, but is uniform over the remote tests. -/
theorem germ_locality_of_witnesses {N : ℕ → Submodule ℝ E}
    [∀ m, (N m).HasOrthogonalProjection] (hP : (⨅ m, N m) ≤ P)
    {D F : Set E} (hd : Dense F)
    (h : ∀ x ∈ D, ∀ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ F, LocalWitness J Q (N m) C x a) :
    GermLocality J P Q D := by
  intro x hx k hk y hw
  apply hP
  refine (Submodule.mem_iInf N).mpr fun m => ?_
  obtain ⟨C, hC, hW⟩ := h x hx m
  refine mem_of_dense_pairings hd hC fun a ha ε hε => ?_
  obtain ⟨u, hu, hh⟩ := hW a ha (ε / 2) (half_pos hε)
  have h₁ := moving_projection_pair (Q := fun n => Q (k n)) (x := x)
    (hu.comp hk.tendsto_atTop) (hw a)
  obtain ⟨n, hn, ht⟩ := ((hk.tendsto_atTop.eventually hh).and
    (Metric.tendsto_nhds.mp h₁ (ε / 2) (half_pos hε))).exists
  obtain ⟨b, hb, hb', he⟩ := hn
  rw [dist_comm, Real.dist_eq] at ht
  refine ⟨b, hb, hb', ?_⟩
  exact (abs_sub_le _ ⟪u (k n), (Q (k n)).starProjection (J x)⟫ _).trans
    (by simp only [Function.comp_apply] at ht; linarith only [ht, he])

end UniqueCFT.Entropy.Kosaki
end
