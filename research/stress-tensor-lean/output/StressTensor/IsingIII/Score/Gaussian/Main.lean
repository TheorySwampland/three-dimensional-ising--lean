module

public import StressTensor.IsingIII.Score.Gaussian.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A uniform bound on the Laplace transform of the average of the
coordinate squares, at any fixed positive parameter in large dimension. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open ProbabilityTheory MeasureTheory Filter

/-- A common bound on linear exponential moments yields an exponential
moment for the mean square, with constants independent of the dimension
and of the underlying probability space. -/
theorem gaussian_square (B t : ℝ) (hB : 0 < B) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin m → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      (∀ u : Fin m → ℝ, Integrable (fun ω => Real.exp (∑ i, u i * X i ω)) μ ∧
        (∫ ω, Real.exp (∑ i, u i * X i ω) ∂μ) ≤ 2 * Real.exp (B * ∑ i, (u i) ^ 2)) →
      Integrable (fun ω => Real.exp (t / m * ∑ i, (X i ω) ^ 2)) μ ∧
        (∫ ω, Real.exp (t / m * ∑ i, (X i ω) ^ 2) ∂μ) ≤ C := by
  obtain ⟨ε, A, hε, hA⟩ := gaussian_small
  refine ⟨2 * Real.exp (2 * B * t * A), by positivity, ?_⟩
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (2 * B * t)).eventually_le_const hε,
    eventually_gt_atTop 0] with m hm hm'
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm'
  rw [mul_div_assoc] at hm
  obtain ⟨hi, hg⟩ := hA (2 * B * (t / m)) (by positivity) hm
  have he : Real.exp (2 * B * (t / m) * A) ^ m = Real.exp (2 * B * t * A) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  intro Ω _ μ _ X hX h
  have hh := gaussian_partial μ X hX h (by positivity : 0 ≤ t / m)
    (Real.exp_pos _).le hi hg Finset.univ (fun _ => 0) (fun _ _ => rfl)
  simpa [he] using hh

end StressTensor.IsingIII.Score
end
