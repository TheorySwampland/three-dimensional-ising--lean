module

public import UniqueCFT.Lattice.Strip.Window.Interior.TensorNorm
import Mathlib.Tactic.Ring

/-! Real and imaginary parts of a complex trial are finite real linear
combinations. The same real coefficients occur in the joint norm and
the reference norm, since conjugating all coefficients leaves their
real scalar products unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy.Kosaki Matrix Filter
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

variable {I : Type*} [Fintype I]

def weight (c : I → ℂ) (i j : I) : ℝ :=
  (c i).re * (c j).re + (c i).im * (c j).im

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem inner_sum_re (v : H) (c : I → ℂ) (w : I → H) (a : I → ℝ)
    (ha : ∀ i, inner ℂ v (w i) = (a i : ℂ)) :
    (inner ℂ v (∑ i, c i • w i)).re = ∑ i, (c i).re * a i := by
  simp only [inner_sum, inner_smul_right, ha, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem norm_sum_sq (c : I → ℂ) (w : I → H) (a : I → I → ℝ)
    (ha : ∀ i j, inner ℂ (w i) (w j) = (a i j : ℂ)) :
    ‖∑ i, c i • w i‖^2 = ∑ i, ∑ j, weight c i j * a i j := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (inner ℂ (∑ i, c i • w i) (∑ i, c i • w i)).re = _
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, ha,
    Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, weight]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem norm_conj_sum_sq (c : I → ℂ) (w : I → H) (a : I → I → ℝ)
    (ha : ∀ i j, inner ℂ (w i) (w j) = (a i j : ℂ)) :
    ‖∑ i, conj (c i) • w i‖^2 = ∑ i, ∑ j, weight c i j * a i j := by
  rw [norm_sum_sq _ _ a ha]
  simp only [weight, Complex.conj_re, Complex.conj_im, neg_mul_neg]

end

variable {U : Type*} [Fintype U]

def combine (r : I → ℝ) (T : I → Matrix U U ℝ) := ∑ i, r i • T i

theorem trace_combine (ρ : Matrix U U ℝ) (r : I → ℝ) (T : I → Matrix U U ℝ) :
    (ρ * combine r T).trace = ∑ i, r i * (ρ * T i).trace := by
  simp only [combine, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]

theorem domain_combine (ρ : Matrix U U ℝ) (c : I → ℂ) (T : I → Matrix U U ℝ) :
    domainSquare ρ (combine (fun i => (c i).re) T) (combine (fun i => (c i).im) T) =
      ∑ i, ∑ j, weight c i j * domainPair ρ (T j) (T i) := by
  simp only [domainSquare, domainPair, combine, Matrix.transpose_sum, transpose_smul,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, trace_sum,
    trace_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, weight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem range_combine (σ : Matrix U U ℝ) (c : I → ℂ) (T : I → Matrix U U ℝ) :
    rangeSquare σ (combine (fun i => (c i).re) T) (combine (fun i => (c i).im) T) =
      ∑ i, ∑ j, weight c i j * rangePair σ (T i) (T j) := by
  simp only [rangeSquare, rangePair, combine, Matrix.transpose_sum, transpose_smul,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, trace_sum,
    trace_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, weight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {J K : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, Fintype (K n)]
    [∀ n, DecidableEq (J n)] [∀ n, DecidableEq (K n)]

theorem combine_bounded (r : I → ℝ) (T : I → ∀ n, Matrix (J n × K n) (J n × K n) ℝ)
    (ht : ∀ i, BoundedTest (T i)) :
    BoundedTest (fun n => combine r (fun i => T i n)) := by
  choose b hb using ht
  refine ⟨∑ i, ‖r i‖ * b i, fun n => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb i n) (norm_nonneg _)

end UniqueCFT.StripWindow.Interior
end
