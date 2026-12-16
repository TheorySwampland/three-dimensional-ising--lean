module

public import UniqueCFT.Analysis.Rigidity.Curve.IndexBase
import Mathlib.Tactic.Ring

/-! Adding a multiple of the denominator cannot change a pole or
either local sign at that pole. In particular the index may be
computed using polynomial remainders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType
open scoped Classical

variable {x : ℝ} {p q : ℝ[X]}

theorem extract_root (x : ℝ) (hq : q ≠ 0) :
    ∃ u : ℝ[X], q = (X - C x)^q.rootMultiplicity x * u ∧ u.eval x ≠ 0 := by
  obtain ⟨u,he,hu⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq x
  exact ⟨u,he,mt dvd_iff_isRoot.mpr hu⟩

theorem pole_preserved (h : pole p q x) (a : ℝ[X]) :
    pole p (q+a*p) x ∧ signRight x (q+a*p) = signRight x q ∧
      signLeft x (q+a*p) = signLeft x q := by
  have hp : p ≠ 0 := (rootMultiplicity_pos'.mp ((Nat.zero_le _).trans_lt h.2)).1
  let n := q.rootMultiplicity x
  obtain ⟨u,hq,hu⟩ := extract_root x h.1
  obtain ⟨v,hv⟩ := (le_rootMultiplicity_iff hp).mp (show n+1 ≤ p.rootMultiplicity x from h.2)
  let w := u+a*(X-C x)*v
  have he : q+a*p = (X-C x)^n*w := by
    rw [hv,pow_succ]
    change q = (X-C x)^n*u at hq
    rw [hq]
    unfold w
    ring
  have hw : w.eval x = u.eval x := by simp [w]
  have hw' : w ≠ 0 := fun h₀ => hu (hw.symm.trans (by rw [h₀,eval_zero]))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [he]
    exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hw'
  · rw [he,mul_comm,rootMultiplicity_mul_X_sub_C_pow hw',
      rootMultiplicity_eq_zero (show ¬w.IsRoot x from hw.trans_ne hu),zero_add]
    exact h.2
  · rw [he,hq,signRight_mul,signRight_mul,signRight_eq_of_eval_eq hw hu]
  rw [he,hq,left_mul,left_mul,left_nonroot (hw.trans_ne hu),left_nonroot hu,hw]

theorem charge_add (p q a : ℝ[X]) (x : ℝ) : charge p (q+a*p) x = charge p q x := by
  by_cases h : pole p q x
  · obtain ⟨hh,hr,hl⟩ := pole_preserved h a
    rw [charge,charge,ite_eq_left hh,ite_eq_left h,jump,jump,signRight_mul,
      signRight_mul,left_mul,left_mul,hr,hl]
  have hn : ¬pole p (q+a*p) x := by
    intro hp
    have ht := (pole_preserved hp (-a)).1
    rw [neg_mul,add_neg_cancel_right] at ht
    exact h ht
  rw [charge,charge,ite_eq_right hn,ite_eq_right h]

theorem index_add (p q a : ℝ[X]) : index p (q+a*p) = index p q :=
  Finset.sum_congr rfl fun x _ => charge_add p q a x

end UniqueCFT.Rigidity.Curve
end
