module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fintype.Basic

/-! Root lists retain multiplicities, including at collisions. A
uniform distortion bound for matched distances gives a bound for
the polynomial, independently of the chosen enumeration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.RealPreparation

open Polynomial
open scoped Classical

private theorem enumerate {α : Type*} (s : Multiset α) :
    ∃ r : Fin s.card → α, Finset.univ.val.map r = s := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.card_zero]
    refine ⟨fun i => Fin.elim0 i,?_⟩
    rw [show (Finset.univ : Finset (Fin 0)) = ∅ from Finset.univ_eq_empty]
    rfl
  | @cons a s ih =>
    obtain ⟨r,hr⟩ := ih
    rw [Multiset.card_cons]
    refine ⟨Fin.cons a r,?_⟩
    rw [Fin.univ_succ,Finset.cons_val,Finset.map_val,Multiset.map_cons,
      Multiset.map_map,Fin.cons_zero]
    have he : Fin.cons a r ∘ (⟨Fin.succ,Fin.succ_injective _⟩ : Fin s.card ↪ Fin (s.card+1)) =
        r := funext fun i => Fin.cons_succ _ _ i
    rw [he,hr]

variable {p q : ℝ[X]} {m : ℕ} {r s : Fin m → ℂ}

def RootList (p : ℝ[X]) (r : Fin m → ℂ) : Prop :=
  p.Monic ∧ Finset.univ.val.map r = p.aroots ℂ

theorem roots_exist (hp : p.Monic) : ∃ r : Fin p.natDegree → ℂ, RootList p r := by
  have hd : (p.aroots ℂ).card = p.natDegree := by
    rw [aroots_def,← (IsAlgClosed.splits _).natDegree_eq_card_roots]
    exact natDegree_map_of_leadingCoeff_ne_zero _ (by rw [hp.leadingCoeff,map_one]; exact one_ne_zero)
  have he := enumerate (p.aroots ℂ)
  rw [hd] at he
  exact he.imp fun _ h => ⟨hp,h⟩

theorem RootList.root (hr : RootList p r) (i : Fin m) : aeval (r i) p = 0 := by
  have hi : r i ∈ p.aroots ℂ := by
    rw [← hr.2]
    exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact (mem_aroots.mp hi).2

theorem RootList.aeval_eq (hr : RootList p r) (x : ℂ) :
    aeval x p = ∏ j, (x - r j) := by
  rw [Splits.aeval_eq_prod_aroots_of_monic (IsAlgClosed.splits _) hr.1,
    ← hr.2,Multiset.map_map]
  rfl

theorem RootList.eval_eq (hr : RootList p r) (x : ℝ) :
    |p.eval x| = ∏ j, ‖(x:ℂ) - r j‖ := by
  have he := hr.aeval_eq (algebraMap ℝ ℂ x)
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at he
  change ((p.eval x : ℝ) : ℂ) = ∏ j, ((x:ℂ)-r j) at he
  have hh := congrArg norm he
  rwa [norm_prod,Complex.norm_real,Real.norm_eq_abs] at hh

theorem RootList.compare (hr : RootList p r) (hs : RootList q s) {x y K : ℝ}
    (h : ∀ i, ‖(y:ℂ) - s i‖ ≤ K * ‖(x:ℂ) - r i‖) :
    |q.eval y| ≤ K^m * |p.eval x| := by
  rw [hs.eval_eq,hr.eval_eq]
  refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h i)).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end UniqueCFT.Rigidity.RealPreparation
end
