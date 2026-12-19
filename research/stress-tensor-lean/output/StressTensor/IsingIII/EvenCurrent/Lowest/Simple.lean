module

public import StressTensor.IsingIII.EvenCurrent.Lowest.Determinant
import Mathlib.Tactic.Ring

/-! On the level of the magnetic dimension, the two-by-two determinant of
centered modes acquires exactly two magnetic factors. The excess decay in
the lattice bound forces every such minor to vanish. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Signed UniqueCFT.Coupling
open Real (exp exp_pos)
open scoped Topology RealInnerProductSpace

namespace Lowest

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {K : CorrelationKernel}
variable {hs : IsScaleCovariant μ Δ} {x y : Space μ}

private theorem coefficient (hx : Mode hs Δ x)
    (hx₀ : (∫ ω, x.val ω ∂μ.toMeasure) = 0) (u : Space μ) {t : ℝ} (ht : 0 ≤ t) :
    cov μ.toMeasure (move hs t x.val) u.val = exp (-t * Δ) * ⟪x, u⟫ := by
  rw [cov, mean_move, hx₀, zero_mul, sub_zero, integral_product, ← S_inner,
    hx t ht, sphere_smul_left]

private theorem squeeze {ζ B M : ℝ} (hζ : 0 < ζ)
    (h : ∀ᶠ t : ℝ in atTop,
      exp (-t * Δ) ^ 2 * |M| ≤ exp (-t * (2 * Δ + ζ)) * B) : M = 0 := by
  have ht : Tendsto (fun t : ℝ => exp (-(ζ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hζ)
  have hz := ht.mul_const B
  rw [zero_mul] at hz
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hz
  filter_upwards [h] with t hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (exp_pos (-t * Δ)))
  refine hh.trans_eq ?_
  rw [← mul_assoc, sq, ← Real.exp_add, ← Real.exp_add]
  ring

theorem minor_zero (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hx : Mode hs Δ x) (hy : Mode hs Δ y)
    (hx₀ : (∫ ω, x.val ω ∂μ.toMeasure) = 0) (hy₀ : (∫ ω, y.val ω ∂μ.toMeasure) = 0)
    (u v : Space μ) : ⟪x, u⟫ * ⟪y, v⟫ - ⟪x, v⟫ * ⟪y, u⟫ = 0 := by
  obtain ⟨C, ζ, _, hζ, hbound⟩ := radial_minor (ν := ν) hμ hs hK
  let M (w : Space μ) := size μ.toMeasure w.val
  apply squeeze (Δ := Δ) (B := C * M x * M y * M u * M v) hζ
  filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with t hdet ht
  have hh := hdet x y u v
  rw [Minor, coefficient hx hx₀ u ht, coefficient hy hy₀ v ht, coefficient hx hx₀ v ht,
    coefficient hy hy₀ u ht, size_move, size_move] at hh
  rw [← abs_of_pos (sq_pos_of_pos (exp_pos (-t * Δ))), ← abs_mul]
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · congr 1
    ring
  · unfold M
    ring

/-- A nonzero centered magnetic mode spans every other centered mode at
the same energy. The coefficient is the real orthogonal projection. -/
theorem simple (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hx : Mode hs Δ x) (hy : Mode hs Δ y)
    (hx₀ : (∫ ω, x.val ω ∂μ.toMeasure) = 0) (hy₀ : (∫ ω, y.val ω ∂μ.toMeasure) = 0)
    (hne : y ≠ 0) : x = (⟪x, y⟫ / ‖y‖ ^ 2) • y := by
  apply ext_inner_right ℝ
  intro u
  have he := sub_eq_zero.mp (minor_zero (ν := ν) hμ hK hx hy hx₀ hy₀ u y)
  rw [real_inner_self_eq_norm_sq] at he
  rw [sphere_smul_left, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))]
  exact he

end Lowest

end StressTensor.IsingIII.EvenCurrent
end
