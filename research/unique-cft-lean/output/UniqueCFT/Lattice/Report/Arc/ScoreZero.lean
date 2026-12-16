module

public import UniqueCFT.Lattice.Report.Arc.Insertion
public import UniqueCFT.Lattice.Report.Arc.WordRatio
import Mathlib.Tactic.Ring

/-! Summing a differentiated observed letter over all replacements of
a containing word gives zero. Each other letter is left arbitrary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n k : ℕ} {b : Base A}

open Posterior (observed odds wordOdds ratio eval_ratio)
open Instrument (overwrite overwrite_val)
open Resampling (Word)

namespace Differential

variable (D : Differential A B) (c : Base B) (T : Reading b n Y)

theorem word_score {i : Site} (hi : i ∈ box k) (x y : Site → Y) :
    ∑ v : Word Y k, D.logScore c T (observed i y) (overwrite (box k) x v i) *
      wordOdds (T.project c D.project) k x v y = 0 := by
  let t : ↥(box k) := ⟨i,hi⟩
  let U := T.project c D.project
  let F := fun (j : ↥(box k)) (z : Y) =>
    (if j = t then D.logScore c T (observed i y) z else 1) * odds U j.val (x j.val) z y
  have he (v : Word Y k) :
      D.logScore c T (observed i y) (overwrite (box k) x v i) * wordOdds U k x v y =
        ∏ j : ↥(box k), F j (v j) := by
    unfold F
    rw [Finset.prod_mul_distrib,Finset.prod_ite_eq' _ t,ite_eq_left (Finset.mem_univ _),
      wordOdds,←Finset.prod_coe_sort]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_)
    · rw [overwrite,dite_eq_left hi]
    rw [overwrite_val]
  refine (Finset.sum_congr rfl fun v _ => he v).trans ?_
  rw [←Fintype.prod_sum F]
  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
  simp only [F,ite_true,odds]
  have hz := D.logScore_zero c T (observed i y)
  refine Eq.trans ?_ ((congrArg (· * Posterior.inverse c (U.value (observed i y) (x i))) hz).trans
    (zero_mul _))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by change _ = U.value _ _ * _ * _; rw [mul_comm _ (D.logScore ..),mul_assoc]

variable [FiniteDimensional ℝ B]

theorem word_insertion {i : Site} (hi : i ∈ box k) (x : Site → Y) (J : Local B Y) :
    ∑ v : Word Y k, prod B Y (prod B Y J (D.fineScore c T i (overwrite (box k) x v i)))
      (ratio (T.project c D.project) k x v) = 0 := by
  apply eval_ext
  intro y
  simp only [map_sum,eval_prod,eval_fineScore,eval_ratio,map_zero,mul_assoc,←Finset.mul_sum]
  rw [D.word_score c T hi,mul_zero]

end Differential

end UniqueCFT.Report.Arc
end
