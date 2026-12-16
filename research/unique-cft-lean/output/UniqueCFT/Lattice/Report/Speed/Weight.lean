module

public import UniqueCFT.Lattice.Report.Speed.Ordered
import Mathlib.Tactic.Ring

/-! Each unnormalized log weight is a continuous linear form in the
radial variables. On actual states its exponential agrees exactly with
the physical Brook reconstruction for every exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Real
open Instrument (overwrite entry region)
open Allowed (evaluation)
open scoped Classical

namespace Radial

variable {A : Type} [Fintype A] (w : Weight) {S : Finset Site}
    (e : Site → A) (x y : ↥S → A)

def letter (i : ↥S) (b : A) : Space A →L[ℝ] ℝ :=
  read w (evaluation i.val (overwrite S e y) b)

def walk (x : ↥S → A) : (↥S → A) → List ↥S → Space A →L[ℝ] ℝ
  | _, [] => 0
  | y, i :: L => (letter w e y i (x i) - letter w e y i (y i)) +
      walk x (Function.update y i (x i)) L

def score : Space A →L[ℝ] ℝ := ordered w e x y

theorem walk_dist (L : List ↥S) (u v : Space A) :
    dist (walk w e x y L u) (walk w e x y L v) ≤ L.length * (2*w.cost*dist u v) := by
  induction L generalizing y with
  | nil => simp [walk]
  | cons i L ih =>
    rw [walk,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((L.length:ℝ) * _),
      add_apply,add_apply,
      sub_apply,sub_apply]
    refine (dist_add_add_le _ _ _ _).trans (add_le_add ?_ (ih _))
    rw [mul_assoc,two_mul]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (read_dist _ _ _ _) (read_dist _ _ _ _))

theorem score_dist (u v : Space A) :
    dist (score w e x y u) (score w e x y v) ≤ S.card * (2*w.cost*dist u v) := by
  exact ordered_dist w e x y u v

def total (u : Space A) := ∑ z, exp (score w e z y u)

theorem total_pos (u : Space A) : 0 < total w e y u :=
  Finset.sum_pos (fun _ _ => exp_pos _) ⟨y,Finset.mem_univ _⟩

def finite (u : Space A) : Law (↥S → A) where
  mass z := exp (score w e z y u) / total w e y u
  positive _ := div_pos (exp_pos _) (total_pos w e y u)
  total := by rw [← Finset.sum_div]; exact div_self (total_pos w e y u).ne'

theorem analytic_mass (u : Space A) :
    AnalyticAt ℝ (fun v => (finite w e y v).mass x) u := by
  have hs (z) := ((score w e z y).analyticAt u).rexp
  exact (hs x).div (Finset.analyticAt_fun_sum _ fun z _ => hs z) (total_pos w e y u).ne'

theorem log_mass_dist (u v : Space A) :
    dist (log ((finite w e y u).mass x)) (log ((finite w e y v).mass x)) ≤
      2 * (S.card * (2*w.cost*dist u v)) := by
  have h (z : ↥S → A) :
      dist (log (exp (score w e z y u))) (log (exp (score w e z y v))) ≤
        S.card * (2*w.cost*dist u v) := by
    rw [log_exp,log_exp]
    exact score_dist w e z y u v
  rw [two_mul]
  exact Speed.log_dist_div (exp_pos _) (exp_pos _) (total_pos w e y u) (total_pos w e y v) (h x)
    (Speed.log_dist_total (fun _ => exp_pos _) (fun _ => exp_pos _) h
      (total_pos w e y u) (total_pos w e y v))

end Radial

namespace Allowed

open Radial

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s : ℕ}
    (W : Allowed P s) (w : Weight) (a : P.menu.A) {S : Finset Site}
    (e : Site → P.menu.A) (x y : ↥S → P.menu.A)

theorem walk_radial (L : List ↥S) :
    exp (walk w e x y L (W.radial w a)) = Brook.ratio (entry W.conditional S e) x y L := by
  induction L generalizing y with
  | nil => simp [walk,Brook.ratio]
  | cons i L ih =>
    rw [walk,add_apply,exp_add,ih,Brook.ratio]
    apply congrArg (· * _)
    rw [sub_apply,letter,letter,read_radial,read_radial,q_evaluation,
      q_evaluation,Law.logRatio_sub,Law.logRatio_sub,sub_sub_sub_cancel_right,exp_sub,
      exp_log (Law.positive _ _),exp_log (Law.positive _ _)]
    rfl

theorem score_radial :
    exp (score w e x y (W.radial w a)) = Brook.weight (entry W.conditional S e) y x :=
  W.ordered_radial w a e x y

theorem finite_radial :
    finite w e y (W.radial w a) = region W.conditional S e y := by
  ext z
  change exp (score w e z y (W.radial w a)) / total w e y (W.radial w a) = _
  simp only [total,score_radial]
  rfl

end Allowed
end UniqueCFT.Report
end
