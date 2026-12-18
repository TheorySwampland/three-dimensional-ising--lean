module

public import StressTensor.Unitarity.Finite.Rotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination

/-! The finite Fourier expansion of a circle matrix coefficient with
a strict angular-speed bound. The frequency set is the same for every
vector and every linear functional. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Real
open scoped RealInnerProductSpace

def band (d : ℝ) : Finset ℤ := Finset.Ioo (-⌈d⌉) ⌈d⌉

@[simp] theorem mem_band {k : ℤ} {d : ℝ} : k ∈ band d ↔ |(k:ℝ)| < d := by
  rw [band, Finset.mem_Ioo, ← neg_lt, Int.lt_ceil, Int.lt_ceil, Int.cast_neg, abs_lt]
  exact and_congr_left' neg_lt

private theorem euler_pair (a b t : ℝ) :
    ((a * cos t + b * sin t : ℝ) : ℂ) =
      (((a:ℂ) - (b:ℂ) * Complex.I) / 2) * Complex.exp ((t:ℂ) * Complex.I) +
      (((a:ℂ) + (b:ℂ) * Complex.I) / 2) * Complex.exp (-(t:ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  linear_combination (b : ℂ) * Complex.sin t * Complex.I_sq

theorem band_wave {k : ℤ} {d : ℝ} (hk : |(k:ℝ)| < d) (a b : ℝ) :
    ∃ c : ℤ → ℂ, ∀ t : ℝ,
      ((a * cos ((k:ℝ)*t) + b * sin ((k:ℝ)*t) : ℝ) : ℂ) =
        ∑ l ∈ band d, c l * Complex.exp ((l:ℂ) * t * Complex.I) := by
  let P : ℂ := ((a:ℂ) - (b:ℂ) * Complex.I) / 2
  let M : ℂ := ((a:ℂ) + (b:ℂ) * Complex.I) / 2
  refine ⟨fun l => (if l = k then P else 0) + (if l = -k then M else 0), ?_⟩
  intro t
  have h₁ : k ∈ band d := mem_band.mpr hk
  have h₂ : -k ∈ band d := by simpa using hk
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    h₁, h₂, ite_true]
  rw [euler_pair]
  simp [P, M, neg_mul]

namespace Rotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : Rotation E) {d : ℝ}

private theorem mode_fourier (hX : ∀ u : E, u ≠ 0 → ‖R.X u‖ < d * ‖u‖)
    {u : E} (hu : ‖u‖ = 1) (he : R.X (R.X u) = -(‖R.X u‖ ^ 2) • u)
    (a : ℝ) (L : E →ₗ[ℝ] ℝ) :
    ∃ c : ℤ → ℂ, ∀ t : ℝ,
      ((a * L (R.U t u) : ℝ) : ℂ) =
        ∑ k ∈ band d, c k * Complex.exp ((k:ℂ) * t * Complex.I) := by
  obtain ⟨k, hk⟩ := R.integral_frequency hu he
  have hk' : |(k:ℝ)| < d := by
    rw [hk, abs_of_nonneg (norm_nonneg _)]
    simpa only [hu, mul_one] using hX u (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  obtain ⟨c,hc⟩ := band_wave hk' (a * L u) (a * L (R.X u) / ‖R.X u‖)
  refine ⟨c,fun t => ?_⟩
  rw [← hc, hk, R.orbit he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  ring

theorem fourier [FiniteDimensional ℝ E] (hX : ∀ u : E, u ≠ 0 → ‖R.X u‖ < d * ‖u‖)
    (u : E) (L : E →ₗ[ℝ] ℝ) :
    ∃ c : ℤ → ℂ, ∀ t : ℝ, (L (R.U t u) : ℂ) =
      ∑ k ∈ band d, c k * Complex.exp ((k:ℂ) * t * Complex.I) := by
  let b := R.symmetric_square.eigenvectorBasis rfl
  have he (i) : R.X (R.X (b i)) = -(‖R.X (b i)‖ ^ 2) • b i := by
    apply R.square_of_eigen (b.norm_eq_one i) (ρ := R.symmetric_square.eigenvalues rfl i)
    exact R.symmetric_square.apply_eigenvectorBasis rfl i
  choose c hc using fun i => R.mode_fourier hX (b.norm_eq_one i) (he i) (b.repr u i) L
  refine ⟨fun k => ∑ i, c i k, fun t => ?_⟩
  conv_lhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, hc, Finset.sum_mul]
  rw [Finset.sum_comm]

end Rotation
end StressTensor.Unitarity
end
