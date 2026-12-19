module

public import StressTensor.IsingIII.Score.Family.Basic

/-! Moment and exponential controls used for a finite magnetic family
on either of its two probability spaces. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {m : ℕ}

/-- A uniform Laplace estimate in every linear direction. -/
def LinearBound (ρ : Measure Ω) (X : Fin m → Ω → ℝ) (B : ℝ) : Prop :=
  ∀ u : Fin m → ℝ, Integrable (fun ω => Real.exp (∑ i, u i * X i ω)) ρ ∧
    (∫ ω, Real.exp (∑ i, u i * X i ω) ∂ρ) ≤ 2 * Real.exp (B * ∑ i, (u i) ^ 2)

/-- Each list of readings has a uniform sub-Gaussian bound, and the
centered average of products has a small second moment. -/
structure Controlled (ρ : Measure Ω) (X Y : Fin m → Ω → ℝ) (B : ℝ) : Prop where
  measurable_left : ∀ i, Measurable (X i)
  measurable_right : ∀ i, Measurable (Y i)
  laplace_left : LinearBound ρ X B
  laplace_right : LinearBound ρ Y B
  means : ∀ i, |∫ ω, X i ω * Y i ω ∂ρ| ≤ B
  square : Integrable (fun ω => (average ρ X Y ω) ^ 2) ρ
  small : (∫ ω, (average ρ X Y ω) ^ 2 ∂ρ) ≤ B / (m : ℝ)

end StressTensor.IsingIII.Score
end
