module

public import UniqueCFT.Entropy.Kosaki.GermProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recovery of a limiting germ from two sides of a plane, followed by
removal of an auxiliary strip. The two-sided constant can depend on the
fixed strip, but not on the accuracy of the near-plane approximation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter Submodule
open scoped Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : E →ₗᵢ[ℝ] H} {P : Submodule ℝ E}
    {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]

theorem projection_best {A : Submodule ℝ H} [A.HasOrthogonalProjection] (u : H)
    {v : H} (hv : v ∈ A) : dist (A.starProjection u) u ≤ dist v u := by
  rw [dist_comm, dist_comm v, dist_eq_norm, dist_eq_norm, starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨v, hv⟩ : A)

/-- The finite conditional mean estimate can be used with any recovery
vector in the record space, not necessarily the minimizer. -/
theorem germ_recovery_of_two_sides
    (h : ∀ b ∈ P, ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∃ f g w : H, dist f (J b) ≤ η ∧ dist g (J b) ≤ η ∧ w ∈ Q n ∧
        dist f w ^ 2 ≤ C * dist f g ^ 2) : GermRecovery J P Q := by
  intro b hb
  obtain ⟨C, hC, hw⟩ := h b hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (2 * Real.sqrt C + 2)
  have hη : 0 < η := by unfold η; positivity
  have he : (2 * Real.sqrt C + 2) * η = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [hw η hη] with n hn
  obtain ⟨f, g, w, hf, hg, hm, hgap⟩ := hn
  have hd := dist_triangle_right f g (J b)
  have ht : dist f w ≤ Real.sqrt C * dist f g := by
    rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt hC]
    exact hgap
  have hfg : dist f g ≤ 2 * η := by linarith only [hd, hf, hg]
  refine (projection_best _ hm).trans_lt ((dist_triangle w f _).trans_lt ?_)
  rw [dist_comm w f]
  linarith only [hf, ht, he, hη, mul_le_mul_of_nonneg_left hfg (Real.sqrt_nonneg C)]

variable {L : ℕ → ℕ → Submodule ℝ H} [∀ m n, (L m n).HasOrthogonalProjection]

/-- The strip estimate need only hold for moving recoveries of a dense
set of fixed bulk tests. The strip width can be selected after the test. -/
def BandApproximation (J : E →ₗᵢ[ℝ] H)
    (Q : ℕ → Submodule ℝ H) [∀ n, (Q n).HasOrthogonalProjection]
    (L : ℕ → ℕ → Submodule ℝ H) [∀ m n, (L m n).HasOrthogonalProjection]
    (D : Set E) : Prop :=
  ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (u : ℕ → H), Tendsto u atTop (𝓝 (J x)) ∧
    ∀ᶠ n in atTop, dist ((Q n).starProjection (u n)) ((L m n).starProjection (u n)) ≤ ε

theorem BandApproximation.fixed {D : Set E} (h : BandApproximation J Q L D)
    (hd : Dense D) (b : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ n in atTop, dist ((Q n).starProjection (J b))
      ((L m n).starProjection (J b)) < ε := by
  obtain ⟨x, hx, hD⟩ := Metric.dense_iff.mp hd b (ε / 6) (by positivity)
  have hb : dist (J x) (J b) < ε / 6 := by rw [J.dist_map]; exact hx
  obtain ⟨m, u, hu, he⟩ := h x hD (ε / 6) (by positivity)
  refine ⟨m, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hu (ε / 6) (by positivity), he] with n hn ht
  have hv := dist_triangle (u n) (J x) (J b)
  have ha := projection_dist_le (Q n) (J b) (u n)
  rw [dist_comm (J b)] at ha
  refine (dist_triangle4 _ ((Q n).starProjection (u n)) ((L m n).starProjection (u n)) _).trans_lt ?_
  linarith only [projection_dist_le (L m n) (u n) (J b), ha, hv, ht, hn, hb, hε]

/-- Strong recovery on every enlarged record space passes to the
unbuffered region by a dense family of strip estimates. -/
theorem germ_recovery_of_band {D : Set E} (hd : Dense D) (h : BandApproximation J Q L D)
    (hrec : ∀ m, GermRecovery J P (L m)) : GermRecovery J P Q := by
  intro b hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m, hm⟩ := h.fixed hd b (half_pos hε)
  filter_upwards [hm, Metric.tendsto_nhds.mp (hrec m b hb) _ (half_pos hε)] with n hn ht
  exact (dist_triangle _ ((L m n).starProjection (J b)) _).trans_lt
    ((add_lt_add hn ht).trans_eq (add_halves ε))

end UniqueCFT.Entropy.Kosaki
end
