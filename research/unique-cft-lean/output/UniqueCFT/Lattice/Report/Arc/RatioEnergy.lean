module

public import UniqueCFT.Lattice.Report.Arc.Ratio
public import UniqueCFT.Lattice.Report.Null.Resampling.OneLetter
import Mathlib.Tactic.Ring

/-! A summable single-site ratio suffices to differentiate an entire
finite assignment. Telescope the ordered sequence of replacements,
retaining absolute convergence in every scalar coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Ratio

open QFTModel.Ising3D Instrument
open Radial hiding shift
open Null.Resampling (overwrite_update)
open Projection (shift change)
open Allowed (evaluation)
open scoped Classical

variable {Y : Type} {w : Weight} {a : Y} {f : (Site → Y) → ℝ}

private theorem evaluation_update (x : Site → Y) (d : Site) (c : Y) :
    evaluation d x c = shift d (Function.update x d c) := by
  funext t
  by_cases ht : t = 0
  · subst t
    simp [shift,evaluation]
  simp [evaluation,shift,ht,add_comm t d]

private theorem shift_twice (x : Site → Y) (i j : Site) :
    shift i (shift j x) = shift (i+j) x := by
  funext t
  simp only [shift,add_assoc,add_comm i j]

variable [Fintype Y] {q : Space Y}
    (ha : ∀ x, HasSum (fun i => change a f i x) (read w x q))
include ha

theorem word_update (x : Site → Y) (d : Site) (c : Y) :
    HasSum (fun i : Site => f (shift i (Function.update x d c)) - f (shift i x))
      (read w (evaluation d x c) q -
        read w (evaluation d x (x d)) q) := by
  apply (Equiv.addRight d).hasSum_iff.mp
  refine ((ha _).sub (ha _)).congr_fun
    fun i => ?_
  have he : Function.update (evaluation d x c) 0 a =
      Function.update (evaluation d x (x d)) 0 a := by simp [evaluation]
  simp only [change,he,sub_sub_sub_cancel_right,Function.comp_apply,Equiv.coe_addRight]
  rw [evaluation_update,evaluation_update,Function.update_eq_self,shift_twice,shift_twice]

theorem word_increment (x : Site → Y) {S : Finset Site} (z b : ↥S → Y) (d : ↥S) :
    let v := before z b (rank S d.val)
    HasSum (fun i : Site => f (shift i (overwrite S x (Function.update v d (z d)))) -
      f (shift i (overwrite S x v))) (increment w x z b d q) := by
  intro v
  have hd : v d = b d := ite_eq_right (lt_irrefl _)
  have ht := word_update ha (overwrite S x v) d.val (z d)
  rw [overwrite_val,hd,←overwrite_update] at ht
  exact ht

private theorem word_partial (x : Site → Y) {S : Finset Site} (z b : ↥S → Y) (k : ℕ) :
    HasSum (fun i : Site => f (shift i (overwrite S x (before z b k))) -
      f (shift i (overwrite S x b)))
      (∑ d : ↥S, if rank S d.val < k then increment w x z b d q else 0) := by
  induction k with
  | zero =>
    rw [show before z b 0 = b from funext fun i => ite_eq_right (Nat.not_lt_zero _)]
    simp
  | succ k ih =>
    have hr (d : ↥S) :
        (if rank S d.val < k+1 then increment w x z b d q else 0) =
          (if rank S d.val < k then increment w x z b d q else 0) +
          (if rank S d.val = k then increment w x z b d q else 0) := by
      split_ifs <;> first | omega | ring
    simp_rw [hr]
    rw [Finset.sum_add_distrib]
    by_cases hk : ∃ d : ↥S, rank S d.val = k
    · obtain ⟨d,hd⟩ := hk
      rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _) (fun j _ hj =>
        ite_eq_right (fun (he : rank S j.val = k) => hj (Subtype.ext
          (rank_injective j.property d.property (he.trans hd.symm))))),ite_eq_left hd]
      have hz : before z b (k+1) = Function.update (before z b k) d (z d) := by
        funext j
        by_cases hj : j = d
        · subst j
          rw [Function.update_self,before,ite_eq_left (by omega)]
        rw [Function.update_of_ne hj,before,before]
        have hne : rank S j.val ≠ k := fun he => hj (Subtype.ext
          (rank_injective j.property d.property (he.trans hd.symm)))
        simp only [show rank S j.val < k+1 ↔ rank S j.val < k by omega]
      have ht := word_increment ha x z b d
      dsimp only at ht
      rw [hd] at ht
      refine (ih.add ht).congr_fun fun i => ?_
      rw [hz]
      ring
    · have he (d : ↥S) : rank S d.val ≠ k := fun h => hk ⟨d,h⟩
      have hz : before z b (k+1) = before z b k := by
        funext d
        have := he d
        simp only [before,show rank S d.val < k+1 ↔ rank S d.val < k by omega]
      simpa only [ite_eq_right (he _),Finset.sum_const_zero,add_zero,hz] using ih

theorem word_sum (x : Site → Y) {S : Finset Site} (z b : ↥S → Y) :
    HasSum (fun i : Site => f (shift i (overwrite S x z)) - f (shift i (overwrite S x b)))
      (score w x z b q) := by
  let k := S.sup (rank S) + 1
  have he (d : ↥S) : rank S d.val < k := Nat.lt_succ_of_le (Finset.le_sup d.property)
  have hz : before z b k = z := funext fun d => ite_eq_left (he d)
  have ht := word_partial ha x z b k
  rw [score,Radial.ordered,sum_apply]
  simpa only [ite_eq_left (he _),hz] using ht

end UniqueCFT.Report.Arc.Ratio
end
