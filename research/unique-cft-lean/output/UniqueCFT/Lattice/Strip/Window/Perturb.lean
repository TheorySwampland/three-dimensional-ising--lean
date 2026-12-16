module

public import UniqueCFT.Lattice.Strip.Window.Trial
import Mathlib.Tactic.Linarith

/-! Changing the finite-volume law on a fixed pair of regions.

The dimension-dependent norm of the trace is absorbed in the accuracy
chosen for each box, before selecting the final sequence of finite
tables. Both the joint density and its marginal product are compared. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Matrix Mutual Kosaki
open scoped Matrix.Norms.L2Operator

section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def traceFunctional (U : Type*) [Fintype U] [DecidableEq U] :
    Matrix U U ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap U ℝ ℝ)

def deviation (ρ σ : Matrix (I × J) (I × J) ℝ) : ℝ :=
  ‖traceFunctional (I × J)‖ * (‖σ - ρ‖ + ‖product σ - product ρ‖)

theorem deviation_nonneg (ρ σ : Matrix (I × J) (I × J) ℝ) : 0 ≤ deviation ρ σ :=
  mul_nonneg (norm_nonneg (traceFunctional (I × J))) (add_nonneg (norm_nonneg _) (norm_nonneg _))

omit [DecidableEq I] [DecidableEq J] in
private theorem continuous_product : Continuous (fun ρ : Matrix (I × J) (I × J) ℝ => product ρ) := by
  apply continuous_matrix
  intro i j
  simp only [product, kroneckerMap_apply, traceRight_apply, traceLeft_apply]
  exact (continuous_finsetSum _ fun k _ => continuous_id.matrix_elem _ _).mul
    (continuous_finsetSum _ fun k _ => continuous_id.matrix_elem _ _)

theorem tendsto_deviation {α : Type*} {l : Filter α} {M : Matrix (I × J) (I × J) ℝ}
    {ρ σ : α → Matrix (I × J) (I × J) ℝ} (hρ : Tendsto ρ l (𝓝 M))
    (hσ : Tendsto σ l (𝓝 M)) : Tendsto (fun n => deviation (ρ n) (σ n)) l (𝓝 0) := by
  have hp := (continuous_product.tendsto M).comp hρ
  have hq := (continuous_product.tendsto M).comp hσ
  simpa only [deviation, Function.comp_apply, sub_self, norm_zero, add_zero, mul_zero] using
    (((hσ.sub hρ).norm.add (hq.sub hp).norm).const_mul ‖traceFunctional (I × J)‖)

private theorem trace_bound {U : Type*} [Fintype U] [DecidableEq U]
    (ρ σ X : Matrix U U ℝ) :
    ‖(σ * X).trace - (ρ * X).trace‖ ≤ ‖traceFunctional U‖ * ‖σ - ρ‖ * ‖X‖ := by
  rw [← trace_sub, ← Matrix.sub_mul, mul_assoc]
  exact ((traceFunctional U).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_mul_le (σ - ρ) X) (norm_nonneg _))

end

variable {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
  {ρ σ X : ∀ n, Matrix (I n × J n) (I n × J n) ℝ}

/-- A bound in the operator norm, uniform over the changing dimensions. -/
def BoundedTest (X : ∀ n, Matrix (I n × J n) (I n × J n) ℝ) : Prop :=
  ∃ B : ℝ, ∀ n, ‖X n‖ ≤ B

/-- Two sequences close enough to have the same bounded trial limits. -/
def Aligned (ρ σ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ) : Prop :=
  Tendsto (fun n => deviation (ρ n) (σ n)) atTop (𝓝 0)

theorem BoundedTest.transpose (h : BoundedTest X) : BoundedTest (fun n => (X n)ᵀ) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun n => ?_⟩
  change ‖(X n)ᵀ‖ ≤ B
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  exact hB n

theorem BoundedTest.mul (h : BoundedTest X)
    {Y : ∀ n, Matrix (I n × J n) (I n × J n) ℝ} (g : BoundedTest Y) :
    BoundedTest (fun n => X n * Y n) := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := g
  exact ⟨A * B, fun n => (norm_mul_le _ _).trans (mul_le_mul (hA n) (hB n)
    (norm_nonneg _) ((norm_nonneg _).trans (hA n)))⟩

theorem Aligned.linear (h : Aligned ρ σ) (hx : BoundedTest X) :
    Tendsto (fun n => (σ n * X n).trace - (ρ n * X n).trace) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hx
  have ht := (show Tendsto _ _ _ from h).mul_const B
  rw [zero_mul] at ht
  refine squeeze_zero_norm (fun n => (trace_bound _ _ _).trans ?_) ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg (traceFunctional (I n × J n)))) (hB n)
    (norm_nonneg _) (deviation_nonneg _ _)

theorem Aligned.reference (h : Aligned ρ σ) (hx : BoundedTest X) :
    Tendsto (fun n => (product (σ n) * X n).trace - (product (ρ n) * X n).trace)
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hx
  have ht := (show Tendsto _ _ _ from h).mul_const B
  rw [zero_mul] at ht
  refine squeeze_zero_norm (fun n => (trace_bound _ _ _).trans ?_) ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg (traceFunctional (I n × J n)))) (hB n)
    (norm_nonneg _) (deviation_nonneg _ _)

theorem Aligned.domain (h : Aligned ρ σ) (hx : BoundedTest X) :
    Tendsto (fun n => domainPair (σ n) (X n) (X n) - domainPair (ρ n) (X n) (X n))
      atTop (𝓝 0) :=
  h.linear (hx.transpose.mul hx)

theorem Aligned.range (h : Aligned ρ σ) (hx : BoundedTest X) :
    Tendsto (fun n => rangePair (product (σ n)) (X n) (X n) -
      rangePair (product (ρ n)) (X n) (X n)) atTop (𝓝 0) :=
  h.reference (hx.mul hx.transpose)

end UniqueCFT.StripWindow
end
