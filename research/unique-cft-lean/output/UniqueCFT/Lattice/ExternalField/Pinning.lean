module

public import UniqueCFT.Lattice.ExternalField.Comparison
public import UniqueCFT.Lattice.ExternalField.PinFactor
public import UniqueCFT.Lattice.Mixing.Block
import Mathlib.Tactic.Ring

/-!
# Cross-ratio comparison at pinned endpoints

Approach each pair of fixed boundary values by two diverging fields.
The common normalization cancels before taking the limit.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open Filter Topology ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*} [Fintype V]

/-- Reciprocal of the maximum weight due to two pinning fields of strength
`t ≥ 0` on disjoint blocks. -/
def pinNorm (S T : Finset V) (t : ℝ) : ℝ :=
  Real.exp (-t * (S.card + T.card : ℝ))

/-- Strong fields select arbitrary patterns. Intersections are allowed,
including incompatible patterns with limiting weight zero. -/
theorem tendsto_part_blockWeight_pattern (J : V → V → ℝ) (g : V → ℝ) (S T : Finset V)
    (u : ↥S → Bool) (v : ↥T → Bool) :
    Tendsto (fun t => pinNorm S T t * part J (g + patternField S u t + patternField T v t))
      atTop (𝓝 (blockWeight J g S T u v)) := by
  simp only [blockWeight, part, Finset.mul_sum]
  apply tendsto_finsetSum
  intro σ _
  have hl := (tendsto_pinFactor S u σ).mul (tendsto_pinFactor T v σ)
  have ht := (tendsto_const_nhds (x := mass J g σ)).mul hl
  have hid : (mass J g σ *
      ((if (fun x : ↥S => σ x.val) = u then 1 else 0) *
       (if (fun y : ↥T => σ y.val) = v then 1 else 0))) =
      (if (fun x : ↥S => σ x.val) = u ∧ (fun y : ↥T => σ y.val) = v
       then mass J g σ else 0) := by
    by_cases hu : (fun x : ↥S => σ x.val) = u <;>
      by_cases hv : (fun y : ↥T => σ y.val) = v <;> simp [hu, hv]
  rw [hid] at ht
  refine ht.congr fun t => ?_
  simp only [pinFactor, mass_field_add, pinNorm, mul_add, Real.exp_add]
  ring

/-- Constant signs yield the four extreme entries of the joint table. -/
theorem tendsto_part_blockWeight (J : V → V → ℝ) (g : V → ℝ) (S T : Finset V)
    (a b : Bool) :
    Tendsto (fun t => pinNorm S T t *
      part J (g + pinField S (sgn a * t) + pinField T (sgn b * t))) atTop
      (𝓝 (blockWeight J g S T (fun _ => a) (fun _ => b))) := by
  simpa only [patternField_const] using
    tendsto_part_blockWeight_pattern J g S T (fun _ => a) (fun _ => b)

/-- The unnormalized four partition sums give a convergent ratio because
both off-diagonal weights are strictly positive in the limit. -/
theorem tendsto_part_extreme (J : V → V → ℝ) (g : V → ℝ) (S T : Finset V)
    (hST : Disjoint S T) :
    Tendsto (fun t =>
      part J (g + pinField S t + pinField T t) * part J (g - pinField S t - pinField T t) /
      (part J (g + pinField S t - pinField T t) * part J (g - pinField S t + pinField T t)))
      atTop (𝓝 (
        blockWeight J g S T (fun _ => true) (fun _ => true) *
        blockWeight J g S T (fun _ => false) (fun _ => false) /
        (blockWeight J g S T (fun _ => true) (fun _ => false) *
         blockWeight J g S T (fun _ => false) (fun _ => true)))) := by
  have ht := tendsto_part_blockWeight J g S T
  have hp := blockWeight_pos J g S T hST
  have hl := ((ht true true).mul (ht false false)).div
    ((ht true false).mul (ht false true)) (mul_pos (hp _ _) (hp _ _)).ne'
  refine hl.congr fun t => ?_
  have hn : 0 < pinNorm S T t := Real.exp_pos _
  simp only [Pi.div_apply, show sgn true = 1 from rfl,
    show sgn false = -1 from rfl, one_mul, neg_one_mul, pinField_neg, ← sub_eq_add_neg]
  rw [mul_mul_mul_comm (pinNorm S T t) _ (pinNorm S T t),
    mul_mul_mul_comm (pinNorm S T t) _ (pinNorm S T t),
    mul_div_mul_left _ _ (mul_pos hn hn).ne']

/-- On any two disjoint blocks the odds ratio of the four extreme
configurations is maximized at zero external field. -/
theorem blockWeight_extreme_le_zero (J : V → V → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (g : V → ℝ) (S T : Finset V) (hST : Disjoint S T) :
    blockWeight J g S T (fun _ => true) (fun _ => true) *
    blockWeight J g S T (fun _ => false) (fun _ => false) /
    (blockWeight J g S T (fun _ => true) (fun _ => false) *
     blockWeight J g S T (fun _ => false) (fun _ => true)) ≤
    blockWeight J 0 S T (fun _ => true) (fun _ => true) *
    blockWeight J 0 S T (fun _ => false) (fun _ => false) /
    (blockWeight J 0 S T (fun _ => true) (fun _ => false) *
     blockWeight J 0 S T (fun _ => false) (fun _ => true)) := by
  apply le_of_tendsto_of_tendsto (tendsto_part_extreme J g S T hST)
    (tendsto_part_extreme J 0 S T hST)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact part_extreme_le_part J hJ g _ _ (pinField_nonneg S ht) (pinField_nonneg T ht)

end UniqueCFT.Mixing
end
