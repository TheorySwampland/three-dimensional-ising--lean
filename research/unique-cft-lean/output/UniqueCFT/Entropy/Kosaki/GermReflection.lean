module

public import UniqueCFT.Entropy.Kosaki.GermRegion
import Mathlib.Tactic.Linarith

/-! Reflection and separation at the limiting plane. The finite reflection
identity fixes every germ vector in the limit. Conditional independence
of the two halves passes through the strongly converging projections. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter Submodule
open scoped Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : E →ₗᵢ[ℝ] H} {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]
    {A B : Submodule ℝ E} {θ : E →ₗᵢ[ℝ] E}

omit [P.HasOrthogonalProjection] in
/-- Strong realization by fixed-plane records, together with the
reflection identity on a dense family, forces pointwise invariance. -/
theorem germ_reflection_fixed (hrec : GermRecovery J P Q)
    {D : Set E} (hd : Dense D)
    (h : ∀ x ∈ D, ∃ u v : ℕ → H, Tendsto u atTop (𝓝 (J x)) ∧
      Tendsto v atTop (𝓝 (J (θ x))) ∧
      ∀ᶠ n in atTop, ∀ w ∈ Q n, ⟪w, u n⟫ = ⟪w, v n⟫)
    (b : E) (hb : b ∈ P) : θ b = b := by
  have he : EqOn (fun x => ⟪b, x⟫) (fun x => ⟪b, θ x⟫) D := by
    intro x hx
    obtain ⟨u, v, hu, hv, hh⟩ := h x hx
    have ht := hrec b hb
    have ha := ht.inner (𝕜 := ℝ) hu
    have hc := ht.inner (𝕜 := ℝ) hv
    rw [J.inner_map_map] at ha hc
    exact tendsto_nhds_unique (ha.congr' (hh.mono fun n hn =>
      hn _ ((Q n).starProjection_apply_mem _))) hc
  have hf : ⟪b, b⟫ = ⟪b, θ b⟫ :=
    he.closure (continuous_const.inner continuous_id) (continuous_const.inner θ.continuous) (hd b)
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [real_inner_self_eq_norm_sq] at hf
  have hz := norm_sub_sq_real b (θ b)
  rw [θ.norm_map] at hz
  nlinarith only [hf, hz]

/-- Conditional independence in its L² pairing form. -/
def GermSeparation (P : Submodule ℝ E) [P.HasOrthogonalProjection] (A B : Submodule ℝ E) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ⟪x, y⟫ = ⟪P.starProjection x, P.starProjection y⟫

theorem GermLimit.separation (hl : GermLimit J P Q) {D F : Set E}
    (hd : (A : Set E) ⊆ closure D) (hf : (B : Set E) ⊆ closure F)
    (h : ∀ x ∈ D, ∀ y ∈ F, ∃ u v : ℕ → H, Tendsto u atTop (𝓝 (J x)) ∧
      Tendsto v atTop (𝓝 (J y)) ∧ ∀ᶠ n in atTop,
        ⟪u n, v n⟫ = ⟪(Q n).starProjection (u n), (Q n).starProjection (v n)⟫) :
    GermSeparation P A B := by
  have he (x : E) (hx : x ∈ D) : EqOn (fun y => ⟪x, y⟫)
      (fun y => ⟪P.starProjection x, P.starProjection y⟫) F := by
    intro y hy
    obtain ⟨u, v, hu, hv, hh⟩ := h x hx y hy
    have ha := hu.inner (𝕜 := ℝ) hv
    have hb := (hl hu).inner (𝕜 := ℝ) (hl hv)
    rw [J.inner_map_map] at ha hb
    exact tendsto_nhds_unique (ha.congr' hh) hb
  intro x hx y hy
  have hy' : EqOn (fun u => ⟪u, y⟫) (fun u => ⟪P.starProjection u, P.starProjection y⟫) D :=
    fun u hu => (he u hu).closure (continuous_const.inner continuous_id)
      (continuous_const.inner P.starProjection.continuous) (hf hy)
  exact hy'.closure (continuous_id.inner continuous_const)
    (P.starProjection.continuous.inner continuous_const) (hd hx)

theorem GermSeparation.inf (h : GermSeparation P A B) (ha : P ≤ A) (hb : P ≤ B) :
    A ⊓ B = P := by
  refine le_antisymm ?_ (le_inf ha hb)
  intro x hx
  have he := h x hx.1 x hx.2
  have ho := starProjection_inner_eq_zero x _ (P.starProjection_apply_mem x)
  rw [inner_sub_left, sub_eq_zero] at ho
  have ht := norm_sub_sq_real x (P.starProjection x)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  rw [ho, real_inner_self_eq_norm_sq] at ht
  have hz : ‖x - P.starProjection x‖ = 0 := by nlinarith only [ht, he]
  exact starProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- On the positive half, the reflected form is exactly the ordinary
inner product of the two conditional means on the plane. -/
theorem GermSeparation.reflected (h : GermSeparation P A B)
    (hθ : ∀ x ∈ P, θ x = x) (hs : ∀ x ∈ A, θ x ∈ B)
    {x y : E} (hx : x ∈ A) (hy : y ∈ A) :
    ⟪θ x, y⟫ = ⟪P.starProjection x, P.starProjection y⟫ := by
  have he := h y hy (θ x) (hs x hx)
  have ho (u : E) : ⟪P.starProjection y, u⟫ =
      ⟪P.starProjection y, P.starProjection u⟫ := by
    rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr
      (P.starProjection_apply_mem _)]
  have hf := θ.inner_map_map (P.starProjection y) x
  rw [hθ _ (P.starProjection_apply_mem y)] at hf
  rw [real_inner_comm, he, ← ho, hf, ho x, real_inner_comm]

/-- The projection of positive-time vectors already fills the limiting
plane space when the latter is contained in the positive half. -/
theorem germ_projection_surjective (ha : P ≤ A) :
    Function.Surjective (fun u : A => P.orthogonalProjectionOnto (u : E)) := by
  intro v
  refine ⟨⟨v, ha v.property⟩, Subtype.ext ?_⟩
  exact starProjection_eq_self_iff.mpr v.property

end UniqueCFT.Entropy.Kosaki
end
