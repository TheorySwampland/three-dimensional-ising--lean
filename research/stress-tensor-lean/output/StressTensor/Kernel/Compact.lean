module

public import StressTensor.Kernel.Weak
public import UniqueCFT.Entropy.Kosaki.GermProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact transfer at a fixed gap. A strongly convergent density on
independent copies turns weak convergence of the input into strong
convergence of the conditional prediction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Submodule UniqueCFT.Entropy.Kosaki
open scoped Topology RealInnerProductSpace

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]
    {J : Lp ℝ 2 ρ →ₗᵢ[ℝ] Lp ℝ 2 P}
    {L : Lp ℝ 2 (ρ.prod ρ) →ₗᵢ[ℝ] Lp ℝ 2 (P.prod P)}
    {u v : ℕ → Lp ℝ 2 P} {M : ℝ}

theorem product_norm (x y : Lp ℝ 2 P) : ‖productVector x y‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [← real_inner_self_eq_norm_sq, productVector_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, mul_pow]

omit [IsProbabilityMeasure ρ] in
private theorem product_span_zero
    (hL : ∀ x y, L (productVector x y) = productVector (J x) (J y))
    (hw : Weak J u 0) (hv : ∀ n, ‖v n‖ ≤ M)
    {w : Lp ℝ 2 (ρ.prod ρ)}
    (hw' : w ∈ span ℝ (productSet (⊤ : Submodule ℝ (Lp ℝ 2 ρ))
      (⊤ : Submodule ℝ (Lp ℝ 2 ρ)))) :
    Tendsto (fun n => ⟪L w, productVector (u n) (v n)⟫) atTop (𝓝 0) := by
  induction hw' using Submodule.span_induction with
  | mem w h =>
    obtain ⟨a, _, b, _, rfl⟩ := h
    simp only [hL, productVector_inner]
    have ht := (hw a).abs.mul_const (‖J b‖ * M)
    rw [inner_zero_right, abs_zero, zero_mul] at ht
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
    rw [Real.dist_eq, sub_zero, abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _))) (abs_nonneg _)
  | zero => simp
  | add a b _ _ ha hb =>
    simpa only [map_add, inner_add_left, zero_add] using ha.add hb
  | smul c a _ ha =>
    simpa only [map_smul, real_inner_smul_left, mul_zero] using ha.const_mul c

/-- Only weak convergence against the magnetic subspace is needed. -/
theorem product_zero
    (hL : ∀ x y, L (productVector x y) = productVector (J x) (J y))
    (hw : Weak J u 0) (hu : ∀ n, ‖u n‖ ≤ M) (hv : ∀ n, ‖v n‖ ≤ M)
    {D : ℕ → Lp ℝ 2 (P.prod P)} {K : Lp ℝ 2 (ρ.prod ρ)}
    (ht : Tendsto D atTop (𝓝 (L K))) :
    Tendsto (fun n => ⟪D n, productVector (u n) (v n)⟫) atTop (𝓝 0) := by
  have hd : Dense ((span ℝ (productSet (⊤ : Submodule ℝ (Lp ℝ 2 ρ))
      (⊤ : Submodule ℝ (Lp ℝ 2 ρ)))) : Set (Lp ℝ 2 (ρ.prod ρ))) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr productSpace_top
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (4 * (M ^ 2 + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨w, hwk, hsw⟩ := Metric.dense_iff.mp hd K δ hδ
  have ha := product_span_zero hL hw hv hsw
  filter_upwards [Metric.tendsto_nhds.mp ht δ hδ,
    Metric.tendsto_nhds.mp ha _ (half_pos hε)] with n h₁ h₂
  have hd' : ‖D n - L w‖ < δ + δ := by
    rw [← dist_eq_norm]
    refine (dist_triangle _ (L K) _).trans_lt (add_lt_add h₁ ?_)
    rw [L.dist_map, dist_comm]
    exact Metric.mem_ball.mp hwk
  have hb : ‖productVector (u n) (v n)‖ ≤ M ^ 2 := by
    rw [product_norm, sq]
    exact mul_le_mul (hu n) (hv n) (norm_nonneg _) ((norm_nonneg _).trans (hu n))
  have he : δ * (4 * (M ^ 2 + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  refine (dist_triangle _ ⟪L w, productVector (u n) (v n)⟫ _).trans_lt
    ((add_lt_add ?_ h₂).trans_eq (add_halves ε))
  rw [Real.dist_eq, ← inner_sub_left]
  apply (abs_real_inner_le_norm _ _).trans_lt
  refine (mul_le_mul hd'.le hb (norm_nonneg _) (by positivity)).trans_lt ?_
  linarith only [he, hδ]

variable {A B : ℕ → Submodule ℝ (Lp ℝ 2 P)}
    [∀ n, (A n).HasOrthogonalProjection] [∀ n, (B n).HasOrthogonalProjection]
    {U V : Submodule ℝ (Lp ℝ 2 ρ)} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    {x : Lp ℝ 2 ρ}

/-- Weak input data are localized in the first record space. The second
projection has no energy outside the limiting magnetic prediction. -/
theorem predict
    (hL : ∀ x y, L (productVector x y) = productVector (J x) (J y))
    (hA : GermLimit J U A) (hB : GermLimit J V B)
    {D : ℕ → Lp ℝ 2 (P.prod P)} {K : Lp ℝ 2 (ρ.prod ρ)}
    (ht : Tendsto D atTop (𝓝 (L K)))
    (hk : ∀ n, ∀ f ∈ A n, ∀ g ∈ B n, ⟪D n, productVector f g⟫ = ⟪f, g⟫)
    (hw : Weak J u x) (hu : ∀ n, ‖u n‖ ≤ M) (hl : ∀ n, u n ∈ A n) :
    Tendsto (fun n => (B n).starProjection (u n)) atTop (𝓝 (J (V.starProjection x))) := by
  have hx := hw.mem hu hl hA
  let y n := (A n).starProjection (J x)
  let e n := u n - y n
  let g n := (B n).starProjection (e n)
  have hy : Tendsto y atTop (𝓝 (J x)) := hA.recovery x hx
  have hw' : Weak J e 0 := by
    intro a
    have h := (hw a).sub ((tendsto_const_nhds (x := J a)).inner (𝕜 := ℝ) hy)
    simpa only [e, ← inner_sub_right, J.inner_map_map, sub_self, inner_zero_right] using h
  have he (n) : ‖e n‖ ≤ M + ‖J x‖ :=
    (norm_sub_le _ _).trans (add_le_add (hu n) ((A n).norm_starProjection_apply_le _))
  have hg (n) : ‖g n‖ ≤ M + ‖J x‖ :=
    ((B n).norm_starProjection_apply_le _).trans (he n)
  have hh := product_zero hL hw' he hg ht
  have hs : Tendsto (fun n => ‖g n‖ ^ 2) atTop (𝓝 0) := by
    refine hh.congr fun n => ?_
    have hm : g n ∈ B n := (B n).starProjection_apply_mem _
    rw [hk n _ ((A n).sub_mem (hl n) ((A n).starProjection_apply_mem _)) _ hm]
    have hv := starProjection_inner_eq_zero (e n) _ hm
    rw [inner_sub_left, sub_eq_zero] at hv
    exact hv.trans (real_inner_self_eq_norm_sq _)
  have hz : Tendsto g atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt
  simpa only [g, e, map_sub, sub_add_cancel, zero_add] using hz.add (hB hy)

end StressTensor.Kernel
end
