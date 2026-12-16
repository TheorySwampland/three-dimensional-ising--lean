module

public import UniqueCFT.Observation.CellLaw
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite subgaussian estimates. Within one color, the only probabilistic
input to the block estimate is centering against the other blocks. Different
colors and scales need no independence at all. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [Fintype Ω]

/-- A subgaussian bound parameterized by its standard deviation proxy. -/
structure Subgaussian (p X : Ω → ℝ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  bound : ∀ t : ℝ, (∑ ω, p ω * Real.exp (t * X ω)) ≤ Real.exp (a ^ 2 * t ^ 2 / 2)

namespace Subgaussian

variable {p X Y : Ω → ℝ} {a b : ℝ}

theorem mono (hX : Subgaussian p X a) (hab : a ≤ b) : Subgaussian p X b := by
  refine ⟨hX.nonneg.trans hab, fun t => (hX.bound t).trans (Real.exp_le_exp.mpr ?_)⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX.nonneg hab _) (sq_nonneg _)) zero_le_two

theorem zero (h1 : ∑ ω, p ω = 1) : Subgaussian p (fun _ => 0) 0 :=
  ⟨le_rfl, fun _ => by simp [h1]⟩

theorem hasSubgaussianMGF [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hX : Subgaussian p X a) (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) :
    HasSubgaussianMGF X (a.toNNReal ^ 2) (finiteLaw p) := by
  have := finiteLaw_probability hp h1
  refine ⟨fun _ => Integrable.of_finite, fun t => ?_⟩
  rw [mgf, integral_finiteLaw hp, NNReal.coe_pow, Real.coe_toNNReal _ hX.nonneg]
  exact hX.bound t

/-- Triangle inequality for standard deviation proxies, by Hölder. -/
theorem add (hX : Subgaussian p X a) (hY : Subgaussian p Y b)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) :
    Subgaussian p (fun ω => X ω + Y ω) (a + b) := by
  let : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  have h := (hX.hasSubgaussianMGF hp h1).add (hY.hasSubgaussianMGF hp h1)
  refine ⟨add_nonneg hX.nonneg hY.nonneg, fun t => ?_⟩
  simpa only [mgf, integral_finiteLaw hp, NNReal.sqrt_sq, NNReal.coe_pow, NNReal.coe_add,
    Real.coe_toNNReal _ hX.nonneg, Real.coe_toNNReal _ hY.nonneg] using h.mgf_le t

theorem sum (s : Finset ι) (Z : ι → Ω → ℝ) (d : ι → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (h : ∀ i ∈ s, Subgaussian p (Z i) (d i)) :
    Subgaussian p (fun ω => ∑ i ∈ s, Z i ω) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero h1
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hp h1

end Subgaussian

/-- Hoeffding's secant estimate on a symmetric interval, with a linear
remainder that integrates to zero under a centered weight. -/
private theorem exp_secant {x r : ℝ} (hx : |x| ≤ r) (t : ℝ) :
    Real.exp (t * x) ≤ Real.exp (r ^ 2 * t ^ 2 / 2) + x * (Real.sinh (t * r) / r) := by
  rcases (abs_nonneg x).trans hx |>.eq_or_lt with hr | hr
  · subst r
    have hx0 := abs_nonpos_iff.mp hx
    simp [hx0]
  let a := (r + x) / (2 * r)
  let b := (r - x) / (2 * r)
  have ha : 0 ≤ a := div_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith [(abs_le.mp hx).2]) (by positivity)
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (t * r)) (Set.mem_univ (-(t * r))) ha hb hab
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  have he : a * (t * r) + b * -(t * r) = t * x := by unfold a b; field_simp; ring
  rw [he] at h
  refine h.trans ?_
  have hc := Real.cosh_le_exp_half_sq (t * r)
  rw [mul_pow, mul_comm (t ^ 2)] at hc
  refine le_trans ?_ (add_le_add_left hc (x * (Real.sinh (t * r) / r)))
  rw [Real.cosh_eq, Real.sinh_eq]
  unfold a b
  apply le_of_eq
  field_simp
  ring

theorem weighted_exp_le_of_centered (W X : Ω → ℝ) (r : ℝ)
    (hW : ∀ ω, 0 ≤ W ω) (hb : ∀ ω, |X ω| ≤ r) (h0 : ∑ ω, W ω * X ω = 0) (t : ℝ) :
    (∑ ω, W ω * Real.exp (t * X ω)) ≤ (∑ ω, W ω) * Real.exp (r ^ 2 * t ^ 2 / 2) := by
  calc
    _ ≤ ∑ ω, W ω * (Real.exp (r ^ 2 * t ^ 2 / 2) + X ω * (Real.sinh (t * r) / r)) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (exp_secant (hb ω) t) (hW ω)
    _ = _ := by
      simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, h0,
        zero_mul, add_zero]

end UniqueCFT.Observation.Signal
end
