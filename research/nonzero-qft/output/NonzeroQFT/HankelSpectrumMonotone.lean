module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Complete monotonicity of bounded positive Hankel sequences.

Adapted from Zhongpu Qiu, *Universal rotational invariance of two-point functions in cubic
lattice models: Ising, Potts and O(N)*, Lean formalization v1.0.0 (2026).
The generic sequence proofs were extracted, renamed and adapted to this project's Lean toolchain.
The adapted material is distributed under the upstream CC BY 4.0 license.

[Original Lean source](https://github.com/whyihaveyou/rp-rotation-lean/blob/d356bb2f5c5a5966d608cc900ccd372c81373389/MathlibProbe/IsingSiteReflection.lean#L373-L449) ·
[Software release](https://doi.org/10.5281/zenodo.24557203) ·
[License](https://creativecommons.org/licenses/by/4.0/). -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Every finite real quadratic form of every shifted Hankel matrix is nonnegative. -/
def HankelPositive (a : ℕ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (c : ι → ℝ) (n : ℕ),
    0 ≤ ∑ i, ∑ j, c i * c j * a (n + d i + d j)

/-- Difference convention for Hausdorff moments, corresponding to multiplication by `1 - t`. -/
def hankelDiff (a : ℕ → ℝ) (n : ℕ) : ℝ := a n - a (n + 1)

private theorem HankelPositive.diff_twice {a : ℕ → ℝ} (h : HankelPositive a) :
    HankelPositive (hankelDiff (hankelDiff a)) := by
  intro ι _ d c n
  let d' : ι ⊕ ι → ℕ := Sum.elim d (fun i => d i + 1)
  let c' : ι ⊕ ι → ℝ := Sum.elim c (fun i => -c i)
  have hh := h _ d' c' n
  simp only [Fintype.sum_sum_type, d', c', Sum.elim_inl, Sum.elim_inr] at hh
  refine hh.trans_eq ?_
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [hankelDiff]
  rw [show n + d i + (d j + 1) = n + d i + d j + 1 by omega,
      show n + (d i + 1) + d j = n + d i + d j + 1 by omega,
      show n + (d i + 1) + (d j + 1) = n + d i + d j + 1 + 1 by omega]
  ring

theorem HankelPositive.nonneg {a : ℕ → ℝ} (h : HankelPositive a) (n : ℕ) : 0 ≤ a n := by
  simpa using h Unit (fun _ => 0) (fun _ => 1) n

/-- A bounded discretely convex sequence is decreasing. -/
private theorem diff_nonneg_of_convex {a : ℕ → ℝ} (h : ∀ n, 0 ≤ hankelDiff (hankelDiff a) n)
    {C : ℝ} (hb : ∀ n, a n ≤ C) (n : ℕ) : 0 ≤ hankelDiff a n := by
  by_contra! hn
  have hs (k : ℕ) : hankelDiff a (n + k) ≤ hankelDiff a n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := h (n + k)
      change 0 ≤ hankelDiff a (n + k) - hankelDiff a (n + k + 1) at hk
      exact (sub_nonneg.mp hk).trans ih
  have hg (k : ℕ) : a n + (k : ℝ) * (-hankelDiff a n) ≤ a (n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hs k
      change a (n + k) - a (n + k + 1) ≤ hankelDiff a n at hk
      push_cast
      rw [← Nat.add_assoc]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((C - a n) / (-hankelDiff a n))
  have hlt := (div_lt_iff₀ (neg_pos.mpr hn)).mp hk
  linarith [hg k, hb (n + k)]

private theorem diff_bounded {a : ℕ → ℝ} {C : ℝ} (hb : ∀ n, |a n| ≤ C) :
    ∀ n, |hankelDiff a n| ≤ 2 * C := fun n => by
  calc |hankelDiff a n| ≤ |a n| + |a (n + 1)| := abs_sub _ _
    _ ≤ _ := by linarith [hb n, hb (n + 1)]

/-- Each iterated difference of a bounded Hankel-positive sequence is nonnegative. -/
theorem HankelPositive.completeMonotone {a : ℕ → ℝ} (ha : HankelPositive a)
    (hb : ∃ C : ℝ, ∀ n, |a n| ≤ C) (k n : ℕ) : 0 ≤ (hankelDiff^[k]) a n := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    obtain ⟨C, hC⟩ := hb
    cases k with
    | zero => exact ha.nonneg n
    | succ k =>
      cases k with
      | zero =>
        exact diff_nonneg_of_convex ha.diff_twice.nonneg
          (fun i => (le_abs_self _).trans (hC i)) n
      | succ k =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ih k (by omega) ha.diff_twice ⟨_, diff_bounded (diff_bounded hC)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
