module

public import UniqueCFT.Lattice.Report.Radial.Limit
public import UniqueCFT.Lattice.Report.Speed.Brook
public import UniqueCFT.Lattice.Report.Speed.Order
import Mathlib.Tactic.Linarith

/-! A single order of all fine cells is used at every radius. The log
weight is a sum of per-site terms which, away from the boundary, do
not depend on the box used to perform the sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Real
open Instrument (region entry overwrite)
open Allowed (evaluation)
open scoped Classical Topology

namespace Instrument.KernelLimit

variable {A : Type} [Fintype A] {K : Site → Instrument A} {ν : CriticalState}
    {Q : Site → (Site → A) → Law A} {S : Finset Site}

theorem compatible (h : KernelLimit K ν.val Q) (e : Site → A) (y : ↥S → A) :
    Brook.Compatible (region Q S e y) (entry Q S e) := by
  intro i x b
  let E := Outside.cube S
  have hl := (h.block E e y (Function.update x i b)).div (h.block E e y x)
    ((region Q S e y).positive x).ne'
  have he := tendsto_pi_nhds.mp (h.entries E e)
  have hr := (he (i,x,b)).div (he (i,x,x i)) ((entry_positive Q S e) _).ne'
  exact tendsto_nhds_unique hl (hr.congr fun j =>
    (block_compatible K ν.val (E.avoids j) e i x b).symm)

end Instrument.KernelLimit

namespace Radial

variable {A : Type} [Fintype A] (w : Weight) {S : Finset Site}
    (e : Site → A) (x y : ↥S → A)

def before (k : ℕ) (i : ↥S) := if rank S i.val < k then x i else y i

def increment (i : ↥S) : Space A →L[ℝ] ℝ :=
  let z := overwrite S e (before x y (rank S i.val))
  read w (evaluation i.val z (x i)) - read w (evaluation i.val z (y i))

def ordered : Space A →L[ℝ] ℝ := ∑ i, increment w e x y i

theorem ordered_dist (u v : Space A) :
    dist (ordered w e x y u) (ordered w e x y v) ≤ S.card * (2*w.cost*dist u v) := by
  rw [ordered,sum_apply,sum_apply,Real.dist_eq,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _ : ↥S, 2*w.cost*dist u v)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.dist_eq,increment,sub_apply,sub_apply,mul_assoc,two_mul]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (read_dist _ _ _ _) (read_dist _ _ _ _))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]

end Radial

namespace Allowed

open Radial

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s : ℕ}
    (W : Allowed P s) (w : Weight) (a : P.menu.A) {S : Finset Site}
    (e : Site → P.menu.A) (x y : ↥S → P.menu.A)

theorem increment_radial (i : ↥S) :
    increment w e x y i (W.radial w a) =
      let q := region W.conditional S e y
      let z := before x y (rank S i.val)
      log (q.mass (Function.update z i (x i))) - log (q.mass z) := by
  let z := before x y (rank S i.val)
  let q := region W.conditional S e y
  have he : z i = y i := ite_eq_right (lt_irrefl _)
  change _ = log (q.mass (Function.update z i (x i))) - log (q.mass z)
  rw [← log_div (q.positive _).ne' (q.positive _).ne']
  have ht : Brook.Compatible q (entry W.conditional S e) := W.limit.compatible e y
  rw [ht,he,increment,sub_apply,read_radial,read_radial,q_evaluation,q_evaluation,
    Law.logRatio_sub,Law.logRatio_sub,sub_sub_sub_cancel_right,
    ← log_div (Law.positive _ _).ne' (Law.positive _ _).ne']
  rfl

theorem sum_increment (k : ℕ) :
    let q := region W.conditional S e y
    ∑ i : ↥S, (if rank S i.val < k then increment w e x y i (W.radial w a) else 0) =
      log (q.mass (before x y k)) - log (q.mass y) := by
  intro q
  induction k with
  | zero =>
    rw [show before x y 0 = y from funext fun i => ite_eq_right (Nat.not_lt_zero _)]
    simp
  | succ k ih =>
    have hr (i : ↥S) :
        (if rank S i.val < k+1 then increment w e x y i (W.radial w a) else 0) =
          (if rank S i.val < k then increment w e x y i (W.radial w a) else 0) +
          (if rank S i.val = k then increment w e x y i (W.radial w a) else 0) := by
      split_ifs <;> first | omega | ring
    simp_rw [hr]
    rw [Finset.sum_add_distrib,ih]
    by_cases hk : ∃ i : ↥S, rank S i.val = k
    · obtain ⟨i,hi⟩ := hk
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj =>
        ite_eq_right (fun he => hj (Subtype.ext (rank_injective j.property i.property (he.trans hi.symm))))), ite_eq_left hi]
      have hz : before x y (k+1) = Function.update (before x y k) i (x i) := by
        funext j
        by_cases hj : j = i
        · subst j
          rw [Function.update_self,before,ite_eq_left (by omega)]
        rw [Function.update_of_ne hj,before,before]
        have hne : rank S j.val ≠ k := fun he => hj (Subtype.ext (rank_injective j.property i.property (he.trans hi.symm)))
        simp only [show rank S j.val < k+1 ↔ rank S j.val < k by omega]
      rw [hz,W.increment_radial]
      dsimp only
      rw [hi]
      unfold q
      ring
    · have he (i : ↥S) : rank S i.val ≠ k := fun h => hk ⟨i,h⟩
      have hz : before x y (k+1) = before x y k := by
        funext i
        have := he i
        simp only [before,show rank S i.val < k+1 ↔ rank S i.val < k by omega]
      simp only [ite_eq_right (he _),Finset.sum_const_zero,add_zero,hz]

theorem ordered_radial :
    exp (ordered w e x y (W.radial w a)) = Brook.weight (entry W.conditional S e) y x := by
  let k := S.sup (rank S) + 1
  have he (i : ↥S) : rank S i.val < k := Nat.lt_succ_of_le (Finset.le_sup i.property)
  have hz : before x y k = x := funext fun i => ite_eq_left (he i)
  have ht := W.sum_increment w a e x y k
  simp only [ite_eq_left (he _),hz] at ht
  have hp := Instrument.entry_positive W.conditional S e
  have hw : 0 < Brook.weight (entry W.conditional S e) y x := hp.ratio_pos x y _
  rw [ordered,sum_apply,ht,region,hp.log_ratio_mass,exp_log hw]

end Allowed
end UniqueCFT.Report
end
