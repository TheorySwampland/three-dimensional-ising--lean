module

public import UniqueCFT.Observation.Mixture
import Mathlib.Tactic.Ring

/-! Linear readout of finite families of spin variables. Each site may be
observed in a direction of arbitrary length, including a masked zero vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open MeasureTheory ProbabilityTheory Gaussian Mixture
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω Ω' ι : Type*} [Fintype ι]

/-- Spin variables are indexed first by site and then by configuration. -/
def linear (v : ι → E) (σ : ι → Ω → ℝ) (i : Ω) : E :=
  ∑ x, σ x i • v x

/-- Orthogonal site readouts, with no nondegeneracy assumption. -/
def Orthogonal (v : ι → E) : Prop := Pairwise fun x y => ⟪v x, v y⟫ = 0

variable {v : ι → E} (σ : ι → Ω → ℝ) (τ : ι → Ω' → ℝ)

theorem inner_linear (v : ι → E) (i : Ω) (y : E) :
    ⟪linear v σ i, y⟫ = ∑ x, σ x i * ⟪v x, y⟫ := by
  simp only [linear, sum_inner, real_inner_smul_left]

theorem linear_smul (v : ι → E) (t : ℝ) (i : Ω) :
    linear (fun x => t • v x) σ i = t • linear v σ i := by
  simp only [linear, Finset.smul_sum, smul_comm t]

omit [Fintype ι] in
theorem Orthogonal.smul (hv : Orthogonal v) (a : ι → ℝ) :
    Orthogonal (fun x => a x • v x) := by
  intro x y h
  rw [real_inner_smul_left, real_inner_smul_right, hv h, mul_zero, mul_zero]

theorem Orthogonal.inner_sum (hv : Orthogonal v) (a : ι → ℝ) (x : ι) :
    ⟪v x, ∑ y, a y • v y⟫ = a x * ‖v x‖ ^ 2 := by
  rw [_root_.inner_sum, Finset.sum_eq_single x]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  · intro y _ hy
    rw [real_inner_smul_right, hv (Ne.symm hy), mul_zero]
  · simp

theorem Orthogonal.inner_sum_sum (hv : Orthogonal v) (a b : ι → ℝ) :
    ⟪∑ x, a x • v x, ∑ x, b x • v x⟫ = ∑ x, ‖v x‖ ^ 2 * a x * b x := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [real_inner_smul_left, hv.inner_sum]
  ring

theorem Orthogonal.norm_sum_sq (hv : Orthogonal v) (a : ι → ℝ) :
    ‖∑ x, a x • v x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 * a x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hv.inner_sum_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem Orthogonal.inner_linear_linear (hv : Orthogonal v) (i : Ω) (j : Ω') :
    ⟪linear v σ i, linear v τ j⟫ = ∑ x, ‖v x‖ ^ 2 * σ x i * τ x j :=
  hv.inner_sum_sum (fun x => σ x i) (fun x => τ x j)

theorem Orthogonal.norm_linear_sq (hv : Orthogonal v)
    (hσ : ∀ x i, σ x i ^ 2 = 1) (i : Ω) :
    ‖linear v σ i‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  unfold linear
  rw [hv.norm_sum_sq]
  simp only [hσ, mul_one]

/-- For Ising spins the quadratic penalty is independent of the configuration,
so conditioning on the observations adds only single-site real fields. -/
theorem Orthogonal.kernel_linear (hv : Orthogonal v)
    (hσ : ∀ x i, σ x i ^ 2 = 1) (i : Ω) (y : E) :
    kernel (linear v σ i) y =
      Real.exp (∑ x, σ x i * ⟪v x, y⟫) / Real.exp ((∑ x, ‖v x‖ ^ 2) / 2) := by
  rw [kernel, Real.exp_sub, inner_linear, hv.norm_linear_sq σ hσ]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype Ω] [Fintype Ω']

/-- Weighted two-replica overlap in terms of the site doses. -/
theorem Orthogonal.integral_weightedPair (hv : Orthogonal v)
    (p : Ω → ℝ) (q : Ω' → ℝ) (w : Ω → Ω' → ℝ) :
    (∫ y, weightedPair p q (linear v σ) (linear v τ) w y ∂stdGaussian E) =
      ∑ i, ∑ j, p i * q j * w i j * Real.exp (∑ x, ‖v x‖ ^ 2 * σ x i * τ x j) := by
  rw [Mixture.integral_weightedPair]
  simp only [hv.inner_linear_linear]

end UniqueCFT.Observation.Signal
end
