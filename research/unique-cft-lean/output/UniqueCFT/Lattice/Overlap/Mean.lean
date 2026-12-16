module

public import UniqueCFT.Lattice.Overlap.Gibbs
public import UniqueCFT.Lattice.Observation.Window
public import UniqueCFT.Observation.ConcentrationTransfer

/-! The exterior mean in axial spin units. A reference magnetization in
an ordinary small window can be compared to the desired mean without
taking a supremum over exterior observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory ProbabilityTheory Real Observation Observation.Gibbs
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {ν : CriticalState} {R s ε Q D u γ A : ℝ}

/-- Cost in units of the axial reference covariance, at a fixed fraction u. -/
theorem axial_window_comparison (hA : 0 < A)
    (h : ∀ r R : ℝ, 1 ≤ r → r ≤ R → A⁻¹ * (r / R) ^ γ ≤
      √(axialCorrelation ν ⌊R⌋₊) / √(axialCorrelation ν ⌊r⌋₊))
    (hu : 0 < u) (hu' : u ≤ 1) (hs : 1 ≤ u * R) :
    axialCorrelation ν ⌊u * R⌋₊ ≤ A ^ 2 * u ^ (-(2 * γ)) * axialCorrelation ν ⌊R⌋₊ := by
  have hR := pos_of_mul_pos_right (zero_lt_one.trans_le hs) hu.le
  have hh := axial_short_distance hA h hs (mul_le_of_le_one_left hR.le hu')
  rw [mul_div_cancel_right₀ _ hR.ne'] at hh
  exact (div_le_iff₀ (axial_pos ν R)).mp hh

/-- Rate in the square exponential of the normalized magnetization. -/
def meanRate (Q : ℝ) : ℝ := (4 * π ^ 2 * Q)⁻¹

theorem meanRate_pos (hQ : 0 < Q) : 0 < meanRate Q := by unfold meanRate; positivity

/-- Uniform loss for replacing a reference magnetization by the full one. -/
def meanCost (D : ℝ) : ℝ := exp (D / (2 * π ^ 2)) * √2

variable {B E ι : Type*} [MeasurableSpace B] {ρ : Measure B}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] {T : Finset Site}
    {r : ι → ↥T} {v : ι → E} {f : B → ℝ} {W : E → ℝ} {Y : B → E}

/-- The truncated mean may be drawn in a different observation space.
The error and the density comparison only concern this one location. -/
theorem normalized_mean_bound (h : WindowBound ν s ε r v)
    (hv : Signal.Orthogonal v) (hε : ε ≤ 1) (i : ι)
    (hQ : 0 < Q) (hq : axialCorrelation ν ⌊s⌋₊ ≤ Q * axialCorrelation ν ⌊R⌋₊)
    (hW : IsDensity (stdGaussian E) W) (h₂ : RpowBound (stdGaussian E) W 2 (√2))
    (hY : MeasurePreserving Y ρ (densityMeasure (stdGaussian E) W))
    (hf : AEMeasurable f ρ) (hD : 0 ≤ D)
    (hd : ∀ᵐ b ∂ρ, (f b - Mixture.mean (gridPrior T) (Signal.linear v (spin r))
        (spin r i) (Y b)) ^ 2 ≤ D * axialCorrelation ν ⌊s⌋₊) :
    SquareExpBound ρ (fun b => f b / √(axialCorrelation ν ⌊R⌋₊))
      (meanRate Q) (meanCost D) := by
  let q := axialCorrelation ν ⌊R⌋₊
  have hp : 0 < q := axial_pos ν R
  have ht := meanRate_pos hQ
  let g := Mixture.mean (gridPrior T) (Signal.linear v (spin r)) (spin r i)
  have ha : 0 < 4 * meanRate Q / q := by positivity
  have hr := (h.row i).trans ((mul_le_of_le_one_left (axial_pos ν s).le hε).trans hq)
  have hs : SquareExpBound (stdGaussian E) g (4 * meanRate Q / q) (√2) := by
    apply grid_squareExpBound ν r hv (r i) ha.le
    apply (mul_le_mul_of_nonneg_left hr (mul_nonneg ha.le (sq_nonneg π))).trans_eq
    change 4 * meanRate Q / q * π ^ 2 * (Q * q) = 1
    unfold meanRate
    field_simp
  have hn : SquareExpBound (stdGaussian E) (fun y => g y / √q) (4 * meanRate Q) (√2) := by
    have he (y : E) : 4 * meanRate Q * (g y / √q) ^ 2 =
        4 * meanRate Q / q * g y ^ 2 := by
      rw [div_pow, Real.sq_sqrt hp.le]
      ring
    constructor
    · simpa only [he] using hs.integrable
    · simpa only [he] using hs.integral_le
  have herr : ∀ᵐ b ∂ρ, (f b / √q - g (Y b) / √q) ^ 2 ≤ D * Q := by
    filter_upwards [hd] with b hb
    rw [← sub_div, div_pow, Real.sq_sqrt hp.le, div_le_iff₀ hp, mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left hq hD)
  have hl := hn.localize hW h₂ hY ht.le (hf.div_const (√q)) herr
  have he : 2 * meanRate Q * (D * Q) = D / (2 * π ^ 2) := by
    unfold meanRate
    field_simp
    ring
  rw [he] at hl
  exact hl

variable {X : Type*}

/-- Applied at one position of the grid, the normalization inside the
spin sum agrees exactly with the exterior mean above. -/
theorem gridSignal_mean_bound {V : Type*} (z : X → V) (x : X)
    {P : B → (V → Bool) → ℝ} [Fintype V] [DecidableEq V]
    (mP : ∀ σ, Measurable fun b => P b σ)
    (h : WindowBound ν s ε r v) (hv : Signal.Orthogonal v) (hε : ε ≤ 1) (i : ι)
    (hQ : 0 < Q) (hq : axialCorrelation ν ⌊s⌋₊ ≤ Q * axialCorrelation ν ⌊R⌋₊)
    (hW : IsDensity (stdGaussian E) W) (h₂ : RpowBound (stdGaussian E) W 2 (√2))
    (hY : MeasurePreserving Y ρ (densityMeasure (stdGaussian E) W)) (hD : 0 ≤ D)
    (hd : ∀ᵐ b ∂ρ, ((∑ σ, P b σ * DSS.sgn (σ (z x))) -
      Mixture.mean (gridPrior T) (Signal.linear v (spin r)) (spin r i) (Y b)) ^ 2 ≤
        D * axialCorrelation ν ⌊s⌋₊) :
    SquareExpBound ρ (fun b => signalMean (P b) (gridSignal ν R z) x)
      (meanRate Q) (meanCost D) := by
  simp only [signalMean, gridSignal, ← mul_div_assoc, ← Finset.sum_div]
  exact normalized_mean_bound h hv hε i hQ hq hW h₂ hY
    (Measurable.aemeasurable (by fun_prop)) hD hd

end UniqueCFT.Overlap
end
