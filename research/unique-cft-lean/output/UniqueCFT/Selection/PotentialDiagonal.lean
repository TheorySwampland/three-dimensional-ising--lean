module

public import UniqueCFT.Selection.PotentialCross
import Mathlib.Tactic.Linarith

/-! The sum of the integrated partials is bounded by the time derivative
of the table. This is the direction needed for the Poincaré estimate.
The proof avoids a joint differentiability assumption by composing a
diagonal increment with a translation of its base point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

/-- Relative time increments read from the same two-label observation. -/
def diagonalRate (F : ℝ → ℝ × ℝ → ℝ) (s h : ℝ) (z : ℝ × ℝ) : ℝ :=
  h⁻¹ * (F (s + h) z - F s z)

private theorem eventually_ae_seq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ → Ω → Prop} (h : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, P n z) :
    ∀ᵐ z ∂μ, ∀ᶠ n in atTop, P n z := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have h' : ∀ᵐ z ∂μ, ∀ n : ℕ, N ≤ n → P n z := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : N ≤ n
    · exact (hN n hn).mono fun _ hz _ => hz
    · exact Eventually.of_forall fun _ hle => False.elim (hn hle)
  exact h'.mono fun _ hz => eventually_atTop.mpr ⟨N, hz⟩

variable {F : ℝ → ℝ × ℝ → ℝ} {G J W : ℝ × ℝ → ℝ} {a b r d s : ℝ}

/-- An almost everywhere common-translation identity yields the correct
one-sided derivative estimate, using only integrability of a majorant
for time increments. The majorant may depend on the observation center. -/
theorem SquareSlope.flux_le (hA : SquareSlope (F s) G J a b r)
    (hm : Measurable (F s)) (hw : Integrable W (labelSquare a b))
    (hi : ∀ᶠ u in 𝓝[>] (0 : ℝ), Integrable (diagonalRate F s u) (labelSquare a b))
    (hb : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      ∀ᵐ z ∂labelSquare a b, |diagonalRate F s u z| ≤ W z)
    (ht : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂labelSquare a b, z ∈ upperSquare a b u →
      F (s + u) (shiftLabel u z) = F s (z.1 + u, z.2))
    (hmean : Tendsto (fun u => ∫ z, diagonalRate F s u z ∂labelSquare a b)
      (𝓝[>] 0) (𝓝 d)) :
    (∫ z, G z + J z ∂labelSquare a b) ≤ d := by
  have := uniformLabel.probability hA.width
  have : IsProbabilityMeasure (labelSquare a b) := by unfold labelSquare; infer_instance
  obtain ⟨h, hs⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  let D (u : ℝ) := shiftedSquare a b u (diagonalRate F s u)
  have hD : ∀ᶠ u in 𝓝[>] (0 : ℝ), Integrable (D u) (labelSquare a b) := by
    filter_upwards [self_mem_nhdsWithin, hi] with u hu hui
    exact shiftedSquare.integrable hA.width (le_of_lt hu) hui
  have hcross : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂labelSquare a b, z ∈ upperSquare a b u →
      D u z = u⁻¹ * (F s (z.1 + u, z.2) - F s (z.1, z.2 - u)) := by
    filter_upwards [ht] with u hu
    filter_upwards [hu] with z hz
    intro hzu
    simp only [D, shiftedSquare, indicator_of_mem hzu, Function.comp_apply,
      diagonalRate, hz hzu]
    rfl
  have hlow : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂labelSquare a b, -(2 * r) ≤ D u z := by
    filter_upwards [self_mem_nhdsWithin, hcross] with u hu hu'
    filter_upwards [hA.cross_lower hu, hu'] with z hz hz'
    by_cases hzu : z ∈ upperSquare a b u
    · exact (hz hzu).trans_eq (hz' hzu).symm
    · simp only [D, shiftedSquare, indicator_of_notMem hzu]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) hA.nonneg)
  have hlim : ∀ᵐ z ∂labelSquare a b, Tendsto (fun n => D (h n) z) atTop (𝓝 (G z + J z)) := by
    filter_upwards [hA.cross_limit hm hs, labelSquare.trim a b,
      eventually_ae_seq (hs.eventually hcross)] with z hz htrim hz'
    refine hz.congr' ?_
    filter_upwards [hs.eventually htrim, hz'] with n hn hn'
    exact (hn' hn.2).symm
  exact integral_le_of_lower_limit (D := fun n => D (h n)) (F := fun z => G z + J z)
    (W := fun _ => 2 * r) (hs.eventually hD) (hA.first.add hA.second)
    (integrable_const _) (hs.eventually hlow) hlim
    ((shiftedSquare.limit hA.width hi hw hb hmean).comp hs)

/-- Identify the integrated difference quotient using a table identity
on a right neighborhood of the observation point. -/
theorem diagonalRate.mean_limit {M : ℝ → ℝ} {t : ℝ}
    (hi : Integrable (F s) (labelSquare a b))
    (hj : ∀ᶠ u in 𝓝[>] (0 : ℝ), Integrable (F (s + u)) (labelSquare a b))
    (hc : (∫ z, F s z ∂labelSquare a b) = M t)
    (hv : ∀ᶠ u in 𝓝[>] (0 : ℝ), (∫ z, F (s + u) z ∂labelSquare a b) = M (t + u))
    (hd : DifferentiableAt ℝ M t) :
    Tendsto (fun u => ∫ z, diagonalRate F s u z ∂labelSquare a b)
      (𝓝[>] 0) (𝓝 (deriv M t)) := by
  refine hd.hasDerivAt.tendsto_slope_zero_right.congr' ?_
  filter_upwards [hj, hv] with u hu hu'
  rw [smul_eq_mul]
  unfold diagonalRate
  rw [integral_const_mul, integral_sub hu hi, hc, hu']

end UniqueCFT.Selection
end
