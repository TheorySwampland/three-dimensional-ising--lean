module

public import UniqueCFT.Lattice.Report.Delete
import Mathlib.Tactic.Linarith

/-! Single-site influence for a coarse report. A fine letter can only
change the likelihood factor of its own coarse cell, even when the
entire coarse table is specified. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Real

variable {I A B O : Type*} [Fintype B]

/-- One-site variation of each log-likelihood. The size vector can
account for nonconstant sampling weights. -/
def Influence (T : (I → A) → Law B) (d : I → ℝ) : Prop :=
  ∀ (i : I) (x y : I → A), (∀ j, j ≠ i → x j = y j) →
    ∀ b, log ((T x).mass b) - log ((T y).mass b) ≤ d i

theorem Influence.oscillation [Fintype I] [DecidableEq I] {T : (I → A) → Law B} {d : I → ℝ}
    (h : Influence T d) (J : Finset I) (b : B) :
    LogOscillation J (fun x => (T x).mass b) (∑ i ∈ J, d i) := by
  induction J using Finset.induction_on with
  | empty =>
    intro x y he
    have hxy : x = y := funext fun i => he i (by simp)
    simp [hxy]
  | @insert i J hi ih =>
    intro x y he
    let z := Function.update x i (y i)
    have hz : ∀ j ∈ Jᶜ, z j = y j := by
      intro j hj
      by_cases hji : j = i
      · subst j
        exact Function.update_self _ _ _
      · exact (Function.update_of_ne hji _ _).trans
          (he j (Finset.mem_compl.mpr (by simp [hji, Finset.mem_compl.mp hj])))
    have h₁ := h i x z (fun _ hj => (Function.update_of_ne hj _ _).symm) b
    have h₂ := ih z y hz
    rw [Finset.sum_insert hi]
    exact (sub_add_sub_cancel _ _ _).symm.le.trans (add_le_add h₁ h₂)

theorem Influence.constant [Fintype I] [DecidableEq I] {T : (I → A) → Law B} {D : ℝ}
    (h : Influence T (fun _ => D)) (J : Finset I) (b : B) :
    LogOscillation J (fun x => (T x).mass b) (J.card * D) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using h.oscillation J b

variable [Fintype O] [DecidableEq O]

/-- A block rule receives a table of fine letters and outputs one letter.
It can read only the entries assigned to its own block. -/
structure BlockRule (π : I → O) (A B : Type*) [Fintype B] where
  law : O → (I → A) → Law B
  respects : ∀ k x y, (∀ i, π i = k → x i = y i) → law k x = law k y

namespace BlockRule

variable {π : I → O} (T : BlockRule π A B)

/-- Coarse cells are independent conditional on the fine table. -/
def joint (x : I → A) : Law (O → B) := Law.array (fun k => T.law k x)

/-- No counting factor from the number of coarse cells occurs. -/
theorem log_change (i : I) (x y : I → A) (hxy : ∀ j, j ≠ i → x j = y j) (b : O → B) :
    log ((T.joint x).mass b) - log ((T.joint y).mass b) =
      log ((T.law (π i) x).mass (b (π i))) - log ((T.law (π i) y).mass (b (π i))) := by
  simp only [joint, Law.array]
  rw [log_prod (fun k _ => ((T.law k x).positive _).ne'),
    log_prod (fun k _ => ((T.law k y).positive _).ne'), ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_single_of_mem (π i) (Finset.mem_univ _)
  intro k _ hk
  have he := T.respects k x y (fun j hj => hxy j (by rintro rfl; exact hk hj.symm))
  rw [he, sub_self]

theorem influence {d : I → ℝ}
    (h : ∀ (i : I) (x y : I → A), (∀ j, j ≠ i → x j = y j) →
      ∀ b, log ((T.law (π i) x).mass b) - log ((T.law (π i) y).mass b) ≤ d i) :
    Influence T.joint d := by
  intro i x y hxy b
  rw [T.log_change i x y hxy]
  exact h i x y hxy _

end BlockRule
end UniqueCFT.Report
end
