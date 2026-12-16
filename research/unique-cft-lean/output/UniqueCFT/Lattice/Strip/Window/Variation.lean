module

public import UniqueCFT.Lattice.Strip.Window.Likelihood
public import UniqueCFT.Entropy.Transfer.Observation
public import UniqueCFT.Entropy.Kosaki.GermRecord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A conditional likelihood and total variation on a finite alphabet.
The reciprocal likelihood is evaluated under the true joint law. This
permits a direct estimate from the thin-strip variation bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Transfer Kosaki

namespace Likelihood

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
    {S B : Finset ι} (E : Finset ι)

/-- First norm of the difference of the joint and product distributions. -/
def variation (S B : Finset ι) :=
  ∑ i, ∑ j, |pair ν S B i j - weight ν i * weight ν j|

theorem integral_pinned (hd : Disjoint S B) (F : Pattern E → Pattern S → Pattern B → ℝ) :
    (∫ x, F (readPattern E x) (readPattern S x) (readPattern B x) ∂ν.toMeasure) =
      ∑ e : Pattern E, weight ν e * ∑ i, ∑ j, pair (PinnedLaw ν e) S B i j * F e i j := by
  let d := split hd rfl
  let f (e : Pattern E) (z : Pattern (S ∪ B)) := F e (d z).1 (d z).2
  change (∫ x, f (readPattern E x) (readPattern (S ∪ B) x) ∂ν.toMeasure) = _
  rw [integral_test ν E (S ∪ B) f]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← d.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f, Equiv.apply_symm_apply]
  rw [← mul_assoc, pair, pair, weight_mul_pinned_apply, show d = split hd rfl from rfl,
    cylinder_split_symm]

theorem integrable_test (S B : Finset ι)
    (F : Pattern E → Pattern S → Pattern B → ℝ) :
    Integrable (fun x => F (readPattern E x) (readPattern S x) (readPattern B x)) ν.toMeasure := by
  have hm (A : Finset ι) : Measurable (readPattern A) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  exact (record_memLp ν.toMeasure ((hm E).prodMk ((hm S).prodMk (hm B)))
    (fun a => F a.1 a.2.1 a.2.2)).integrable (by norm_num)

theorem integrable_ratio (S B : Finset ι) (g : ℝ → ℝ) :
    Integrable (fun x => g (ratio ν S E B x)) ν.toMeasure := by
  let f (a : Pattern (S ∪ (E ∪ B))) (b : Pattern E) (c : Pattern (S ∪ E) × Pattern (E ∪ B)) :=
    g (weight ν a * weight ν b / (weight ν c.1 * weight ν c.2))
  have hm (A : Finset ι) : Measurable (readPattern A) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  simp only [ratio_eq]
  exact (record_memLp ν.toMeasure
    ((hm (S ∪ (E ∪ B))).prodMk ((hm E).prodMk ((hm (S ∪ E)).prodMk (hm (E ∪ B)))))
    (fun a => f a.1 a.2.1 a.2.2)).integrable (by norm_num)

variable {ν} (h : Positive ν)
include h

theorem pinned_pair (S B : Finset ι) (x : ι → Bool) :
    pair (PinnedLaw ν (readPattern E x)) S B (readPattern S x) (readPattern B x) =
      given ν (S ∪ B) E x := by
  rw [← mass_union, given_eq_pinned h]
  rfl

theorem ratio_pinned (S B : Finset ι) (x : ι → Bool) :
    let z := PinnedLaw ν (readPattern E x)
    ratio ν S E B x =
      pair z S B (readPattern S x) (readPattern B x) /
        (weight z (readPattern S x) * weight z (readPattern B x)) := by
  dsimp only
  rw [pinned_pair E h, ← given_eq_pinned h, ← given_eq_pinned h]
  have hm := (mass_pos h E x).ne'
  simp only [ratio_eq, given, Finset.union_assoc, Finset.union_comm B E]
  field_simp

/-- The posterior dependence in a thin band controls the change of
reference measure, averaged over the actual observed labels. -/
theorem inverse_variation (hd : Disjoint S B) :
    (∫ x, |1 - (ratio ν S E B x)⁻¹| ∂ν.toMeasure) ≤
      ∑ e : Pattern E, weight ν e * variation (PinnedLaw ν e) S B := by
  let r (e : Pattern E) (i : Pattern S) (j : Pattern B) :=
    let z := PinnedLaw ν e
    |1 - (weight z i * weight z j / pair z S B i j)|
  simp_rw [ratio_pinned E h, inv_div]
  rw [integral_pinned ν E hd r]
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg ν e)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  let z := PinnedLaw ν e
  by_cases hq : pair z S B i j = 0
  · change pair z S B i j * _ ≤ _
    rw [hq, zero_mul]
    exact abs_nonneg _
  change pair z S B i j * |1 - (weight z i * weight z j / pair z S B i j)| ≤ _
  conv_lhs =>
    lhs
    rw [← abs_of_nonneg (pair_nonneg z i j)]
  rw [← abs_mul, mul_sub, mul_one, mul_div_cancel₀ _ hq]

end Likelihood

end UniqueCFT.StripWindow
end
