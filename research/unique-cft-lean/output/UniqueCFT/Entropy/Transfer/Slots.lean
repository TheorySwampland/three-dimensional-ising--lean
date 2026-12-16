module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Replacing the coordinates of a bounded test one at a time

A slot can have its own input alphabet and signal space. The contraction
and the modulus of continuity do not depend on the size of the alphabet.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Filter
open scoped Topology

structure Averaging (P E : Type*) (d : E → E → ℝ) where
  value : E → (P → ℝ) → ℝ
  bound : ∀ x f, (∀ p, |f p| ≤ 1) → |value x f| ≤ 1
  contract : ∀ x f g (δ : ℝ), (∀ p, |f p| ≤ 1) → (∀ p, |g p| ≤ 1) →
    (∀ p, |f p - g p| ≤ δ) → |value x f - value x g| ≤ δ
  shift : ∀ x y f, (∀ p, |f p| ≤ 1) → |value x f - value y f| ≤ d x y

variable {ι : Type*} [DecidableEq ι] {P E : ι → Type*}
    {d : ∀ i, E i → E i → ℝ}

abbrev Label (P : ι → Type*) := ∀ i, P i

namespace Averaging

variable (R : ∀ i, Averaging (P i) (E i) (d i)) (F : Label P → ℝ)

def replace : List ι → Label E → Label P → ℝ
  | [], _, a => F a
  | i :: l, x, a => (R i).value (x i) (fun p => replace l x (Function.update a i p))

variable {F}

theorem replace_bound (hf : ∀ a, |F a| ≤ 1) (l : List ι) (x : Label E) (a : Label P) :
    |replace R F l x a| ≤ 1 := by
  induction l generalizing a with
  | nil => exact hf a
  | cons i l ih => exact (R i).bound _ _ fun p => ih _

theorem replace_congr (l : List ι) {x y : Label E} {a b : Label P}
    (hx : ∀ i ∈ l, x i = y i) (ha : ∀ i ∉ l, a i = b i) :
    replace R F l x a = replace R F l y b := by
  induction l generalizing a b with
  | nil =>
    exact congrArg F (funext fun i => ha i (by simp))
  | cons i l ih =>
    simp only [replace, hx i List.mem_cons_self]
    apply congrArg
    funext p
    apply ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    rw [Function.update_of_ne hji, Function.update_of_ne hji]
    exact ha j (by simp [hj, hji])

theorem before_congr {i : ι} {l : List ι} (hi : i ∉ l)
    {x y : Label E} {a b : Label P} (hx : ∀ j, j ≠ i → x j = y j)
    (ha : ∀ j, j ≠ i → a j = b j) :
    (fun p => replace R F l x (Function.update a i p)) =
      (fun p => replace R F l y (Function.update b i p)) := by
  funext p
  refine replace_congr R l (fun j hj => hx j (fun he => hi (he ▸ hj))) ?_
  intro j _
  by_cases hji : j = i
  · subst j
    simp
  rw [Function.update_of_ne hji, Function.update_of_ne hji, ha j hji]

theorem replace_difference (hf : ∀ a, |F a| ≤ 1) (l : List ι)
    (x y : Label E) (a : Label P) :
    |replace R F l x a - replace R F l y a| ≤
      (l.map (fun i => d i (x i) (y i))).sum := by
  induction l generalizing a with
  | nil => simp [replace]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, replace]
    refine (abs_sub_le _ ((R i).value (y i)
      (fun p => replace R F l x (Function.update a i p))) _).trans ?_
    exact add_le_add ((R i).shift _ _ _ (fun _ => replace_bound R hf _ _ _))
      ((R i).contract _ _ _ _ (fun _ => replace_bound R hf _ _ _)
        (fun _ => replace_bound R hf _ _ _) (fun _ => ih _))

omit [DecidableEq ι] in
lemma tendsto_sum {s : ℕ → ι → ℝ} (l : List ι)
    (hs : ∀ i, Tendsto (fun n => s n i) atTop (𝓝 0)) :
    Tendsto (fun n => (l.map (s n)).sum) atTop (𝓝 0) := by
  induction l with
  | nil => simp
  | cons i l ih => simpa using (hs i).add ih

theorem moving_test {B : ℕ → ι → Type*}
    (K : ∀ n i, Averaging (B n i) (E i) (d i))
    (f : ∀ n, Label (B n) → ℝ) (hf : ∀ n a, |f n a| ≤ 1) (l : List ι)
    (x y : ℕ → Label E) (a : ∀ n, Label (B n))
    (hx : ∀ i, Tendsto (fun n => d i (x n i) (y n i)) atTop (𝓝 0)) :
    Tendsto (fun n => |replace (K n) (f n) l (x n) (a n) -
      replace (K n) (f n) l (y n) (a n)|) atTop (𝓝 0) :=
  squeeze_zero (fun _ => abs_nonneg _)
    (fun n => replace_difference (K n) (hf n) l _ _ _) (tendsto_sum l hx)

end Averaging
end UniqueCFT.Entropy.Transfer
end
