module

public import NonzeroQFT.RegularityAnalyticPullback
public import NonzeroQFT.RegularityFourierBound
public import NonzeroQFT.RegularitySine
public import NonzeroQFT.RegularityTorus

/-! A common domain and bound for joint analytic extensions of real cube functions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Metric

/-- Uniform disk bounds for the one-variable sections of a family of continuous real
cube functions give joint analytic extensions on one complex configuration ball. The
extensions have a common modulus bound and agree with the original functions on the
real ball of the same radius. -/
theorem exists_uniform_analytic_extension_of_bounded_coordinate_sections
    {J ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : J → (ι → ℝ) → ℝ) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hf : ∀ j, ContinuousOn (f j) (closedBall 0 r))
    (hsec : ∀ j i (u : ι → ℝ), ‖u‖ ≤ r → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 (2 * r)) ∧ (∀ z ∈ ball 0 (2 * r), ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, |t| ≤ r → G t = (f j (Function.update u i t) : ℂ)) :
    ∃ ρ > 0, ∃ M ≥ 0, ∀ j, ∃ G : (ι → ℂ) → ℂ,
      AnalyticOnNhd ℂ G (ball 0 ρ) ∧ (∀ z ∈ ball 0 ρ, ‖G z‖ ≤ M) ∧
      ∀ x ∈ ball (0 : ι → ℝ) ρ, G (fun i => (x i : ℂ)) = (f j x : ℂ) := by
  let c := r / Real.exp 1
  let γ := 1 / (2 * Real.pi)
  let g := 2 * Real.pi * (γ / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hg : 0 < g := mul_pos (by positivity) (half_pos hγ)
  obtain ⟨σ, hσ, M, hM, htorus⟩ :=
    exists_uniform_analytic_extension_of_mFourierCoeff_decay (d := ι) hB hg
  obtain ⟨ρ, hρ, W, hW, hWmaps, hWreal⟩ := exists_analytic_sine_inverse_chart (ι := ι) hc hσ
  refine ⟨ρ, hρ, M, hM, fun j => ?_⟩
  obtain ⟨q, hq, hstrip⟩ := exists_periodic_sine_sections_fixed hr (hf j) (hsec j)
  have hcoeff (k : ι → ℤ) (i : ι) :
      ‖UnitAddTorus.mFourierCoeff q k‖ ≤ B * Real.exp (-g * |(k i : ℝ)|) := by
    simpa only [g, neg_mul] using norm_mFourierCoeff_le_of_strip q.continuous
      (half_pos hγ) (half_lt_self hγ) k i (hstrip i)
  obtain ⟨G, hG, hGbound, hGreal⟩ := htorus q hcoeff
  refine ⟨G ∘ W, fun z hz => (hG (W z) (hWmaps z hz)).comp (hW z hz),
    fun z hz => hGbound (W z) (hWmaps z hz), ?_⟩
  intro x hx
  obtain ⟨u, hu, hsin⟩ := hWreal x hx
  change G (W (fun i => (x i : ℂ))) = (f j x : ℂ)
  rw [hu, hGreal u, hq u]
  exact congrArg (fun v => (f j v : ℂ)) hsin

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
