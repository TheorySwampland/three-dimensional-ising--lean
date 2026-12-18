module

public import StressTensor.Orbit.Recovery

/-! Uniform quadratic approximation by lattice smoothings and convergence
in probability at every fixed scale give a common limiting observable. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory
open scoped Topology

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Λ}

theorem mean_abs_le {F : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hm : Measurable F) (hi : Integrable (fun ω => F ω ^ 2) P)
    (he : (∫ ω, F ω ^ 2 ∂P) ≤ δ^2) :
    (∫ ω, |F ω| ∂P) ≤ δ := by
  have hp := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable
    (by norm_num : (1 : ENNReal) ≤ 2)
  have ha : (∫ ω, (2*δ) * |F ω| ∂P) ≤ ∫ ω, F ω ^ 2 + δ^2 ∂P := by
    refine integral_mono_ae (hp.abs.const_mul _) (hi.add (integrable_const _))
      (Eventually.of_forall fun ω => ?_)
    nlinarith [sq_nonneg (|F ω|-δ), sq_abs (F ω)]
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,
    probReal_univ,one_smul] at ha
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * δ by positivity)).mp
  linarith

omit [IsProbabilityMeasure P] in
theorem square_comparison {X Y : Ω → ℝ} {B ε : ℝ}
    (hx : Integrable (fun ω => X ω ^ 2) P)
    (hy : Integrable (fun ω => Y ω ^ 2) P)
    (hd : Integrable (fun ω => (Y ω - X ω) ^ 2) P)
    (hb : (∫ ω, X ω ^ 2 ∂P) ≤ B)
    (he : (∫ ω, (Y ω - X ω) ^ 2 ∂P) ≤ ε) :
    (∫ ω, Y ω ^ 2 ∂P) ≤ 2*(B+ε) := by
  have ha : (∫ ω, Y ω ^ 2 ∂P) ≤ ∫ ω, 2*(X ω ^ 2 + (Y ω - X ω)^2) ∂P := by
    refine integral_mono_ae hy ((hx.add hd).const_mul _) (Eventually.of_forall fun ω => ?_)
    nlinarith [sq_nonneg (2*X ω-Y ω)]
  rw [integral_const_mul,integral_add hx hd] at ha
  linarith

theorem recover_probability {π : Ω → Λ} (hp : MeasurePreserving π P Q)
    (X : ℕ → Ω → ℝ) (Y : ∀ t : ℝ, 0 < t → ℕ → Ω → ℝ)
    (G : ∀ t : ℝ, 0 < t → Λ → ℝ)
    (hm : ∀ n, Measurable (X n)) (hy : ∀ t ht n, Measurable (Y t ht n))
    (hg : ∀ t ht, Measurable (G t ht))
    (hi : ∀ n, Integrable (fun ω => X n ω ^ 2) P)
    (hj : ∀ t ht n, Integrable (fun ω => Y t ht n ω ^ 2) P)
    (hb : ∃ B : ℝ, ∀ᶠ n in atTop, (∫ ω, X n ω ^ 2 ∂P) ≤ B)
    (hl : ∀ t ht, TendstoInMeasure P (Y t ht) atTop (G t ht ∘ π))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n in atTop,
      ∀ t : ℝ, ∀ ht : 0 < t, t < τ → (∫ ω, (Y t ht n ω - X n ω)^2 ∂P) ≤ ε) :
    ∃ J : Λ → ℝ, Measurable J ∧ TendstoInMeasure P X atTop (J ∘ π) ∧
      ∀ (s : ℕ → ℝ) (hs : ∀ n, 0 < s n), Tendsto s atTop (𝓝 0) →
        TendstoInMeasure Q (fun n => G (s n) (hs n)) atTop J := by
  have hX n := (memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mpr (hi n)
  have hY t ht n := (memLp_two_iff_integrable_sq (hy t ht n).aestronglyMeasurable).mpr (hj t ht n)
  have hx n := (hX n).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  refine recover_L1 hp X G hx ?_
  intro ε hε
  obtain ⟨B,hB⟩ := hb
  obtain ⟨τ,hτ,he⟩ := ha _ (sq_pos_of_pos (half_pos hε))
  refine ⟨τ,hτ,fun t ht hsmall => ?_⟩
  have hd (n : ℕ) : Integrable (fun ω => (Y t ht n ω - X n ω)^2) P :=
    ((hY t ht n).sub (hX n)).integrable_sq
  have hc : ∀ᶠ n in atTop, (∫ ω, Y t ht n ω ^ 2 ∂P) ≤ 2*(B+(ε/2)^2) := by
    filter_upwards [he,hB] with n hn hn'
    exact square_comparison (hi n) (hj t ht n) (hd n) hn' (hn t ht hsmall)
  obtain ⟨hG,hlim⟩ := Route.l1_limit_of_square_bound (hy t ht)
    ((hg t ht).comp hp.measurable) (hl t ht) (hj t ht) hc
  refine ⟨(hp.integrable_comp (hg t ht).aestronglyMeasurable).mp hG,?_⟩
  filter_upwards [he,hlim.eventually_lt_const (half_pos hε)] with n hn hu
  have hy' := (hY t ht n).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hq := mean_abs_le (half_pos hε) ((hy t ht n).sub (hm n)) (hd n) (hn t ht hsmall)
  have h₁ : Integrable (fun ω => |Y t ht n ω - X n ω|) P := (hy'.sub (hx n)).abs
  have h₂ : Integrable (fun ω => |Y t ht n ω - G t ht (π ω)|) P := (hy'.sub hG).abs
  refine lt_of_le_of_lt (integral_mono_ae ((hx n).sub hG).abs (h₁.add h₂) ?_) ?_
  · refine Eventually.of_forall fun ω => ?_
    dsimp
    rw [abs_sub_comm (Y t ht n ω) (X n ω)]
    exact abs_sub_le _ _ _
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂]
  exact (add_lt_add_of_le_of_lt hq hu).trans_eq (add_halves ε)

end StressTensor.Orbit
end
