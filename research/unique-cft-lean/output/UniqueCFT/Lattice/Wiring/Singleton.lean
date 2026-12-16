module

public import UniqueCFT.Lattice.Wiring.Pair
import IsingI.Barrier.GKS

/-!
# Single-site terminals

An external field supported at one site has an exact hyperbolic tangent
factor. In particular a single-site terminal costs no inverse arm and
requires no intact buffer.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open IsingI
open scoped Classical

variable {V : Type*} [Fintype V] {h k : V → ℝ} {x : V}

private theorem mass_of_singleton (J : V → V → ℝ) (k : V → ℝ)
    (hx : ∀ i, i ≠ x → h i = 0) (σ : V → Bool) :
    mass J (k + h) σ = mass J k σ *
      (Real.cosh (h x) + Real.sinh (h x) * sgn (σ x)) := by
  have he : ∑ i, h i * sgn (σ i) = h x * sgn (σ x) := by
    refine Finset.sum_eq_single_of_mem x (Finset.mem_univ _) ?_
    intro i _ hi
    rw [hx i hi, zero_mul]
  simp only [mass, hamiltonian, Pi.add_apply, add_mul, Finset.sum_add_distrib, he,
    ← add_assoc]
  rw [Real.exp_add]
  cases σ x with
  | false => rw [show sgn false = -1 from rfl, mul_neg_one, mul_neg_one, ← sub_eq_add_neg,
      Real.cosh_sub_sinh]
  | true => rw [show sgn true = 1 from rfl, mul_one, mul_one, Real.cosh_add_sinh]

private theorem part_of_singleton (J : V → V → ℝ) (k : V → ℝ)
    (hx : ∀ i, i ≠ x → h i = 0) :
    part J (k + h) = part J k * (Real.cosh (h x) + Real.sinh (h x) * mean J k x) := by
  calc
    _ = ∑ σ, mass J k σ * (Real.cosh (h x) + Real.sinh (h x) * sgn (σ x)) :=
      Finset.sum_congr rfl fun σ _ => mass_of_singleton J k hx σ
    _ = part J k * Real.cosh (h x) + Real.sinh (h x) * (mean J k x * part J k) := by
      rw [mean, average_mul_part, Finset.mul_sum, part, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    _ = _ := by ring

/-- The one-site field response equals the zero-field spin correlation
times the transmission factor of the single terminal edge. -/
theorem mean_of_singleton (J : V → V → ℝ) (hx : ∀ i, i ≠ x → h i = 0) (y : V) :
    mean J h y = Real.tanh (h x) * correlation J 0 x y := by
  have hp : part J h = part J 0 * Real.cosh (h x) := by
    simpa only [zero_add, mean_zero, mul_zero, add_zero] using part_of_singleton J 0 hx
  have he : mean J h y * part J h =
      Real.cosh (h x) * (mean J 0 y * part J 0) +
      Real.sinh (h x) * (correlation J 0 x y * part J 0) := by
    simp only [mean, correlation, average_mul_part, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hm := mass_of_singleton J 0 hx σ
    rw [zero_add] at hm
    rw [hm]
    ring
  apply mul_right_cancel₀ (part_pos J h).ne'
  rw [he, hp, mean_zero, Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos (h x)
  field_simp
  ring

/-- One terminal has a singleton support and the other is arbitrary. -/
theorem wirePair_of_singleton (J : V → V → ℝ) (hx : ∀ i, i ≠ x → h i = 0) (k : V → ℝ) :
    wirePair J h k = Real.tanh (h x) * mean J k x := by
  have hneg : ∀ i, i ≠ x → (-h) i = 0 := fun i hi => by rw [Pi.neg_apply, hx i hi, neg_zero]
  rw [wirePair_comm, wirePair, sub_eq_add_neg k h, part_of_singleton J k hx,
    part_of_singleton J k hneg, Pi.neg_apply, Real.cosh_neg, Real.sinh_neg,
    Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos (h x)
  have hp := part_pos J k
  have he : part J k * (Real.cosh (h x) + Real.sinh (h x) * mean J k x) +
      part J k * (Real.cosh (h x) + -Real.sinh (h x) * mean J k x) =
      2 * part J k * Real.cosh (h x) := by ring
  rw [he]
  field_simp
  ring

private theorem tanh_le_one (a : ℝ) : Real.tanh a ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos a)]
  exact (Real.sinh_lt_cosh a).le

theorem mean_le_of_singleton {J : V → V → ℝ} (hJ : ∀ i j, 0 ≤ J i j)
    (hx : ∀ i, i ≠ x → h i = 0) (y : V) :
    mean J h y ≤ correlation J 0 x y := by
  rw [mean_of_singleton J hx y]
  exact mul_le_of_le_one_left (Barrier.correlation_nonneg hJ _ _) (tanh_le_one _)

theorem wirePair_le_of_singleton {J : V → V → ℝ} (hJ : ∀ i j, 0 ≤ J i j)
    (hx : ∀ i, i ≠ x → h i = 0) (hk : 0 ≤ k) :
    wirePair J h k ≤ mean J k x := by
  rw [wirePair_of_singleton J hx]
  exact mul_le_of_le_one_left (mean_nonneg J hJ _ hk _) (tanh_le_one _)

end UniqueCFT.Wiring
end
