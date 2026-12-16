module

public import UniqueCFT.Lattice.Report.Null.Resampling.OneLetter
import Mathlib.Tactic.Ring

/-! Exact recovery of the perturbation of the energy of a finite
word. The ordered partial words telescope before summing over the
translation lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open Projection (shift bracket Decay)
open scoped Classical

variable {Y : Type} [Fintype Y] {r C : ℝ} {w : Weight} {f : (Site → Y) → ℝ}

private theorem bracket_partial (hf : Decay r C f) (hw : w.value^2*r < 1) (a : Y)
    (x : Site → Y) {S : Finset Site} (z b : ↥S → Y) (k : ℕ) :
    HasSum (fun i : Site => f (shift i (overwrite S x (before z b k))) -
      f (shift i (overwrite S x b)))
      (∑ d : ↥S, if rank S d.val < k then increment w x z b d (bracket w a f) else 0) := by
  induction k with
  | zero =>
    rw [show before z b 0 = b from funext fun i => ite_eq_right (Nat.not_lt_zero _)]
    simp
  | succ k ih =>
    have hr (d : ↥S) :
        (if rank S d.val < k+1 then increment w x z b d (bracket w a f) else 0) =
          (if rank S d.val < k then increment w x z b d (bracket w a f) else 0) +
          (if rank S d.val = k then increment w x z b d (bracket w a f) else 0) := by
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
      have ht := bracket_increment hf hw a x z b d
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

theorem bracket_score (hf : Decay r C f) (hw : w.value^2*r < 1) (a : Y)
    (x : Site → Y) {S : Finset Site} (z b : ↥S → Y) :
    HasSum (fun i : Site => f (shift i (overwrite S x z)) - f (shift i (overwrite S x b)))
      (score w x z b (bracket w a f)) := by
  let k := S.sup (rank S) + 1
  have he (d : ↥S) : rank S d.val < k := Nat.lt_succ_of_le (Finset.le_sup d.property)
  have hz : before z b k = z := funext fun d => ite_eq_left (he d)
  have ht := bracket_partial hf hw a x z b k
  rw [score,ordered,sum_apply]
  simpa only [ite_eq_left (he _),hz] using ht

set_option maxHeartbeats 500000 in
theorem consistent_bracket (hf : Decay r C f) (hw : w.value^2*r < 1) (a : Y) :
    Consistent w a (bracket w a f) := by
  intro k x z d c
  have ht := (bracket_score hf hw a x (Function.update z d c) (fun _ => a)).sub
    (bracket_score hf hw a x z (fun _ => a))
  have hh := bracket_update hf hw a (overwrite (box k) x z) d.val c
  rw [overwrite_val,←overwrite_update] at hh
  simp only [sub_sub_sub_cancel_right] at ht
  exact ht.unique hh

end UniqueCFT.Report.Null.Resampling
end
