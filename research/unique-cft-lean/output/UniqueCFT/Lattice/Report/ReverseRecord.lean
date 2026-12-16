module

public import UniqueCFT.Lattice.Report.ReverseChange
import Mathlib.Tactic.Positivity

/-! Reverse conditioning for the actual report formula on an arbitrary
finite set of coarse cells. Omitting an output never increases the bound
for changing one fine entry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Response.Block Real
open scoped Classical

namespace BlockRule

variable {A B I O : Type} [Fintype B] [DecidableEq O] {cell : I → O} (T : BlockRule cell A B)

def report (s : Finset O) (x : I → A) : Law (↥s → B) :=
  Law.array fun k : ↥s => T.law k.val x

theorem report_mass (s : Finset O) (y : O → B) (x : I → A) :
    (T.report s x).mass (s.restrict y) = T.probability s y x :=
  Finset.prod_coe_sort s (fun i => (T.law i x).mass (y i))

theorem report_posterior [Fintype I] [DecidableEq I] [Fintype A] (p : Law (I → A))
    (s : Finset O) (y : O → B) :
    p.posterior (T.report s) (s.restrict y) = p.observed T.law s y := by
  ext x
  simp only [Law.posterior, Law.observed, Law.tilt, T.report_mass s y, probability]

theorem report_influence {c : ℝ} (hc : 0 ≤ c) (s : Finset O)
    (h : ∀ i : I, ∀ x y : I → A, (∀ j, j ≠ i → x j = y j) → ∀ b,
      log ((T.law (cell i) x).mass b) - log ((T.law (cell i) y).mass b) ≤ c) :
    Influence (T.report s) (fun _ => c) := by
  intro i x y hxy z
  change log (∏ k : ↥s, (T.law k.val x).mass (z k)) -
    log (∏ k : ↥s, (T.law k.val y).mass (z k)) ≤ c
  rw [log_prod (fun k _ => ((T.law k.val x).positive _).ne'),
    log_prod (fun k _ => ((T.law k.val y).positive _).ne'), ← Finset.sum_sub_distrib]
  have hz (k : ↥s) (hk : k.val ≠ cell i) :
      log ((T.law k.val x).mass (z k)) - log ((T.law k.val y).mass (z k)) = 0 := by
    rw [T.respects k.val x y (fun j hj => hxy j (by rintro rfl; exact hk hj.symm)), sub_self]
  by_cases hi : cell i ∈ s
  · rw [Finset.sum_eq_single_of_mem ⟨cell i,hi⟩ (Finset.mem_univ _)
      (fun k _ hk => hz k (fun he => hk (Subtype.ext he)))]
    exact h i x y hxy _
  · rw [Finset.sum_eq_zero (fun k _ => hz k (fun he => hi (he ▸ k.property)))]
    exact hc

end BlockRule

namespace Formula

variable {A : Type} [Fintype A] {φ : A → A} {r m : ℝ} (F : Formula φ r m)

def unitCost : ℝ := ∑ b, F.changeCost b

theorem unitCost_nonneg (hm : 0 < m) : 0 ≤ F.unitCost :=
  Finset.sum_nonneg fun b _ => F.changeCost_nonneg hm b

theorem report_bound (hm : 0 < m) {H : A → ℝ} (hH : ∀ a, |H a| ≤ 1)
    {n : ℕ} (hn : 0 < n) (t : ℝ) (a : A) (J s : Finset Site) :
    Influence (((F.update hn t H).compile J a).report s)
      (fun _ => F.unitCost * (|t| / (n:ℝ)^3)) := by
  apply BlockRule.report_influence _ (mul_nonneg (F.unitCost_nonneg hm) (by positivity))
  intro j x y h b
  exact (F.compile_change hm hH t hn a J j x y h b).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := F.changeCost) (fun b _ => F.changeCost_nonneg hm b)
      (Finset.mem_univ b)) (by positivity))

end Formula
end UniqueCFT.Report
end
