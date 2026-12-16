module

public import UniqueCFT.Lattice.Report.Law
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Algebra.BigOperators.Field

/-! Brook's reconstruction on a finite alphabet. The input consists
solely of one-site conditional probabilities at finitely many records.
The reconstructed probabilities are analytic on the positive orthant.
Compatibility is used only to identify the reconstructed law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Brook

open scoped Classical

variable {I A : Type} [DecidableEq I]

abbrev Entry (I A : Type) := I × (I → A) × A

def Positive (q : Entry I A → ℝ) : Prop := ∀ z, 0 < q z

/-- Change all coordinates in the list to the values in x. -/
def walk (x : I → A) : (I → A) → List I → (I → A)
  | y, [] => y
  | y, i::l => walk x (Function.update y i (x i)) l

theorem walk_mem (x y : I → A) (l : List I) (i : I) :
    walk x y l i = if i ∈ l then x i else y i := by
  induction l generalizing y with
  | nil => simp [walk]
  | cons j l ih =>
    rw [walk, ih]
    by_cases h : i = j
    · subst j; simp
    · simp [h]

/-- Relative mass accumulated when replacing y by x. -/
def ratio (q : Entry I A → ℝ) (x : I → A) : (I → A) → List I → ℝ
  | _, [] => 1
  | y, i::l => q (i, y, x i) / q (i, y, y i) * ratio q x (Function.update y i (x i)) l

variable {q : Entry I A → ℝ}

theorem Positive.ratio_pos (h : Positive q) (x y : I → A) (l : List I) :
    0 < ratio q x y l := by
  induction l generalizing y with
  | nil => exact zero_lt_one
  | cons i l ih => exact mul_pos (div_pos (h _) (h _)) (ih _)

variable [Fintype I] [Fintype A]

theorem Positive.ratio_analytic (h : Positive q) (x y : I → A) (l : List I) :
    AnalyticAt ℝ (fun u => ratio u x y l) q := by
  have ha (z : Entry I A) : AnalyticAt ℝ (fun u => u z) q :=
    (ContinuousLinearMap.proj z : (Entry I A → ℝ) →L[ℝ] ℝ).analyticAt q
  induction l generalizing y with
  | nil => exact analyticAt_const
  | cons i l ih => exact ((ha _).div (ha _) (h _).ne').mul (ih _)

def weight (q : Entry I A → ℝ) (a x : I → A) := ratio q x a Finset.univ.toList

def mass (q : Entry I A → ℝ) (a x : I → A) := weight q a x / ∑ y, weight q a y

theorem Positive.total_pos (h : Positive q) (a : I → A) : 0 < ∑ y, weight q a y :=
  Finset.sum_pos (fun _ _ => h.ratio_pos _ _ _) ⟨a, Finset.mem_univ _⟩

theorem Positive.mass_analytic (h : Positive q) (a x : I → A) :
    AnalyticAt ℝ (fun u => mass u a x) q :=
  (h.ratio_analytic x a _).div
    (Finset.analyticAt_fun_sum _ (fun y _ => h.ratio_analytic y a _)) (h.total_pos a).ne'

def law (q : Entry I A → ℝ) (h : Positive q) (a : I → A) : Law (I → A) where
  mass := mass q a
  positive x := div_pos (h.ratio_pos x a _) (h.total_pos a)
  total := by simp only [mass, ← Finset.sum_div, div_self (h.total_pos a).ne']

/-- Compatibility of all single-coordinate replacements. -/
def Compatible (p : Law (I → A)) (q : Entry I A → ℝ) : Prop :=
  ∀ i y b, p.mass (Function.update y i b) / p.mass y = q (i,y,b) / q (i,y,y i)

variable {p : Law (I → A)}

theorem Compatible.ratio_eq (h : Compatible p q) (x y : I → A) (l : List I) :
    ratio q x y l = p.mass (walk x y l) / p.mass y := by
  induction l generalizing y with
  | nil => rw [ratio, walk, div_self (p.positive _).ne']
  | cons i l ih =>
    rw [ratio, walk, ih, ← h]
    exact div_mul_div_cancel₀' (p.positive _).ne' _ _

theorem Compatible.weight_eq (h : Compatible p q) (a x : I → A) :
    weight q a x = p.mass x / p.mass a := by
  have he : walk x a Finset.univ.toList = x := funext fun i => by simp [walk_mem]
  rw [weight, h.ratio_eq, he]

theorem Compatible.law_eq (h : Compatible p q) (hq : Positive q) (a : I → A) :
    law q hq a = p := by
  ext x
  change mass q a x = _
  simp only [mass, h.weight_eq, ← Finset.sum_div, p.total,
    div_div_div_cancel_right₀ (p.positive a).ne', div_one]

end UniqueCFT.Report.Brook
end
