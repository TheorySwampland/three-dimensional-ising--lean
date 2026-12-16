module

public import UniqueCFT.Selection.ChartWardDerivative
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Reciprocity from two marked windows. The functional is used only
additively on the displayed finite list of tests. The target may be
matrices over a commutative ring with nilpotents. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.ChartWard

open scoped Matrix

/-- Pair of windows with the two orders of insertion. -/
def window (χ ψ : Point → ℝ) (p : Pair) : ℝ :=
  χ p.1 * ψ p.2 + ψ p.1 * χ p.2

theorem differentiable_window {χ ψ : Point → ℝ} (hχ : Differentiable ℝ χ)
    (hψ : Differentiable ℝ ψ) : Differentiable ℝ (window χ ψ) :=
  ((hχ.comp differentiable_fst).mul (hψ.comp differentiable_snd)).add
    ((hψ.comp differentiable_fst).mul (hχ.comp differentiable_snd))

/-- Weight for the pairing of the two labels. -/
def weight (a : Pair → ℝ) (p : Pair) : ℝ := sq (p.1 - p.2) * a p

theorem weight_window_swap (χ ψ : Point → ℝ) :
    weight (window χ ψ) ∘ Prod.swap = weight (window χ ψ) := by
  funext p
  simp only [Function.comp_apply, weight, Prod.fst_swap, Prod.snd_swap, window]
  rw [sq_sub_comm]
  ac_rfl

/-- Infinitesimal scalar variation in the left or right slot. -/
def left (v : Motion) (a : Pair → ℝ) (p : Pair) : ℝ := scale v p.1 * a p

def right (v : Motion) (a : Pair → ℝ) (p : Pair) : ℝ := scale v p.2 * a p

theorem sum_left (a : Pair → ℝ) : ∑ v ∈ ten, left v (coefficient v * a) = weight a := by
  funext p
  simp only [Finset.sum_apply, left, Pi.mul_apply, ← mul_assoc, ← Finset.sum_mul]
  rw [weighted_scale_left]
  rfl

theorem sum_right (a : Pair → ℝ) : ∑ v ∈ ten, right v (coefficient v * a) = -weight a := by
  funext p
  simp only [Finset.sum_apply, right, Pi.mul_apply, ← mul_assoc, ← Finset.sum_mul]
  rw [weighted_scale_right, neg_mul]
  rfl

variable {ι R : Type*} [CommRing R] (K : (Pair → ℝ) →+ Matrix ι ι R)

/-- Exchange of the windows transposes the pairing. -/
theorem pair_symmetric (χ ψ : Point → ℝ)
    (hs : K (weight (window χ ψ) ∘ Prod.swap) = (K (weight (window χ ψ)))ᵀ) :
    (K (weight (window χ ψ))).IsSymm := by
  rw [weight_window_swap] at hs
  exact hs.symm

variable [Fintype ι] (D : Matrix ι ι R)

/-- Variation in the source convention, with the common scalar weight
included in the generator on labels. -/
def residual (v : Motion) (a : Pair → ℝ) : Matrix ι ι R :=
  K (action v a) + Dᵀ * K (left v a) + K (right v a) * D

/-- Exact elimination of the differential terms, also in the presence
of errors in the Ward identities. Only their sum affects reciprocity. -/
theorem sum_residual {a : Pair → ℝ} (ha : Differentiable ℝ a) :
    ∑ v ∈ ten, residual K D v (coefficient v * a) =
      Dᵀ * K (weight a) - K (weight a) * D := by
  simp only [residual, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← map_sum, sum_action ha, sum_left, sum_right, map_zero, zero_add, map_neg,
    neg_mul, sub_eq_add_neg]

/-- A single cancellation on a pair of differentiable windows implies
symmetry of the label generator in the paired form. -/
theorem generator_symmetry {χ ψ : Point → ℝ} (hχ : Differentiable ℝ χ)
    (hψ : Differentiable ℝ ψ)
    (h : ∑ v ∈ ten, residual K D v (coefficient v * window χ ψ) = 0) :
    K (weight (window χ ψ)) * D = Dᵀ * K (weight (window χ ψ)) := by
  rw [sum_residual K D (differentiable_window hχ hψ)] at h
  exact (sub_eq_zero.mp h).symm

end UniqueCFT.Selection.ChartWard
end
