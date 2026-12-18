module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact expansions on the finite alphabet of a folded bond.

Truncate the exponential series at a common order and correct its error
by interpolation at the finitely many allowed inputs. Only a fixed number
of low coefficients change, and each correction vanishes in the limit.
The same argument absorbs a small prescribed multiple of a bond insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route.Polynomial

open Filter _root_.Polynomial
open scoped Topology

private theorem degree_bound (S : Finset ℝ) (f : ℝ → ℝ) :
    (Lagrange.interpolate S id f).natDegree ≤ S.card := by
  by_cases h : Lagrange.interpolate S id f = 0
  · simp [h]
  exact le_of_lt ((natDegree_lt_iff_degree_lt h).mpr
    (Lagrange.degree_interpolate_lt f (Set.injOn_id _)))

private theorem small_correction (S : Finset ℝ) (e : ℕ → ℝ → ℝ)
    (he : ∀ t ∈ S, Tendsto (fun n => e n t) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun n => (Lagrange.interpolate S id (e n)).coeff i) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum S fun t ht =>
    (he t ht).mul_const ((Lagrange.basis S id t).coeff i)
  simpa only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    zero_mul, Finset.sum_const_zero] using ht

/-- Strict positivity of the series coefficients lets one realize nearby
data exactly by finite positive sums, for every sufficiently large cutoff.
No restriction on the signs of the evaluation nodes is needed. -/
theorem eventually_expansion (S : Finset ℝ) {c : ℕ → ℝ} (hc : ∀ i, 0 < c i)
    (f : ℕ → ℝ → ℝ)
    (hf : ∀ t ∈ S, Tendsto (fun n => f n t - ∑ i ∈ Finset.range n, c i * t ^ i)
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ p : ℕ → ℝ, (∀ i, 0 < p i) ∧
      ∀ t ∈ S, f n t = ∑ i ∈ Finset.range n, p i * t ^ i := by
  let e (n : ℕ) (t : ℝ) := f n t - ∑ i ∈ Finset.range n, c i * t ^ i
  let P (n : ℕ) := Lagrange.interpolate S id (e n)
  have hp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (S.card + 1), 0 < c i + (P n).coeff i := by
    apply (eventually_all_finset _).mpr
    intro i _
    have ht : Tendsto (fun n => c i + (P n).coeff i) atTop (𝓝 (c i)) := by
      simpa only [add_zero] using (small_correction S e hf i).const_add (c i)
    exact ht.eventually_const_lt (hc i)
  filter_upwards [hp, eventually_gt_atTop S.card] with n hn hn'
  refine ⟨fun i => c i + (P n).coeff i, ?_, ?_⟩
  · intro i
    by_cases hi : i ≤ S.card
    · exact hn i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    simp only [P, coeff_eq_zero_of_natDegree_lt ((degree_bound S (e n)).trans_lt (lt_of_not_ge hi)), add_zero]
    exact hc i
  · intro t ht
    have hv : (P n).eval t = e n t := Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) ht
    have hd : (P n).natDegree < n := (degree_bound S _).trans_lt hn'
    simp only [add_mul, Finset.sum_add_distrib, ← eval_eq_sum_range' hd, hv, e]
    ring

private theorem taylor (β t : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, β ^ i / (i.factorial : ℝ) * t ^ i)
      atTop (𝓝 (Real.exp (β * t))) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [mul_pow, div_mul_eq_mul_div] using
    (NormedSpace.expSeries_div_hasSum_exp (β * t)).tendsto_sum_nat

/-- The exponential of an edge and the residual after absorbing a small
multiple of an edge insertion admit exact nonnegative expansions on the
same alphabet and with the same number of terms. -/
theorem exists_poly (S : Finset ℝ) {β : ℝ} (hb : 0 < β) :
    ∃ (d : ℝ) (n : ℕ) (p q : ℕ → ℝ), 0 < d ∧ d < 1 ∧
      (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧ ∀ t ∈ S,
        Real.exp (β * t) = ∑ i ∈ Finset.range n, p i * t ^ i ∧
        Real.exp (β * t) * (1 - d * t) = ∑ i ∈ Finset.range n, q i * t ^ i := by
  let c (i : ℕ) := β ^ i / (i.factorial : ℝ)
  have hc (i : ℕ) : 0 < c i := div_pos (pow_pos hb _) (Nat.cast_pos.mpr i.factorial_pos)
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp := eventually_expansion S hc (fun _ t => Real.exp (β * t)) (fun t _ => by
    simpa only [sub_self] using (taylor β t).const_sub (Real.exp (β * t)))
  have hq := eventually_expansion S hc (fun n t => Real.exp (β * t) * (1 - d n * t))
    (fun t _ => by
      have ht := (((hd.mul_const t).const_sub 1).const_mul (Real.exp (β * t))).sub (taylor β t)
      simpa only [zero_mul, sub_zero, mul_one, sub_self] using ht)
  obtain ⟨n, ⟨p, hp', ep⟩, ⟨q, hq', eq⟩, hd'⟩ :=
    (hp.and (hq.and (hd.eventually_lt_const one_pos))).exists
  exact ⟨d n, n, p, q, by unfold d; positivity, hd', fun i => (hp' i).le, fun i => (hq' i).le,
    fun t ht => ⟨ep t ht, eq t ht⟩⟩

end StressTensor.Route.Polynomial
end
