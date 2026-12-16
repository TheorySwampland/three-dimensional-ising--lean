module

public import UniqueCFT.Lattice.Report.Polymer.Scalar
public import UniqueCFT.Lattice.Report.Radial.State
import Mathlib.Tactic.Ring

/-! Truncation to the box of radius m is exponentially accurate in
each strictly weaker atomic norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

open Radial (cut cut_eq)

theorem cut_uses (a : A) (m : ℕ) {x y : Site → A} {i : Site} (he : x i = y i) :
    cut a m x i = cut a m y i := by
  by_cases hi : i ∈ around 0 m
  · rw [cut_eq a x hi,cut_eq a y hi,he]
  simp [cut,Radial.pin,Instrument.overwrite,hi]

theorem Bound.tail_le [Fintype Y] {f : Table A X Y} (h : Bound t 0 J f C)
    (hr : 1 ≤ r) (hrt : r < t) (a : A) (m : ℕ) :
    Bound r 0 J (fun x => f x - f (cut a m x)) (2*C*(r/t)^m) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have ht := hp.trans hrt
  induction h with
  | zero =>
    rw [mul_zero,zero_mul,show (fun x => (0:Table A X Y) x - (0:Table A X Y) (cut a m x)) = 0 by funext; simp]
    exact .zero
  | @atom f S n C hc hs hf hC hsize =>
    by_cases hn : n ≤ m
    · have hz : (fun x => f x - f (cut a m x)) = 0 := by
        funext x
        exact sub_eq_zero.mpr (hf x (cut a m x) fun i hi =>
          (cut_eq a x (mem_around.mpr ((mem_around.mp (hc.radius hi)).trans hn))).symm)
      rw [hz]
      exact Bound.zero.mono (by positivity)
    have h₁ : Bound r 0 J f (r^n*C) := .atom hc hs hf hC hsize
    have h₂ : Bound r 0 J (fun x => f (cut a m x)) (r^n*C) :=
      .atom hc hs (fun x y he => hf _ _ fun i hi => cut_uses a m (he i hi)) hC
        (fun _ _ => hsize _ _)
    refine (h₁.sub h₂).mono ?_
    have he := pow_le_pow_of_le_one (div_nonneg hp.le ht.le)
      (div_le_one_of_le₀ hrt.le ht.le) (Nat.le_of_not_ge hn)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (t^n*C)))
    rw [div_pow]
    have hh := mul_div_cancel₀ (r^n) (pow_ne_zero n ht.ne')
    rw [show 2 * (t^n*C) * (r^n/t^n) = 2*C*(t^n*(r^n/t^n)) by ring,hh]
    exact le_of_eq (by ring)
  | @add f g C D _ _ ih ig =>
    have he : (fun x => (f+g) x - (f+g) (cut a m x)) =
        (fun x => f x - f (cut a m x)) + (fun x => g x - g (cut a m x)) :=
      funext fun _ => add_sub_add_comm _ _ _ _
    rw [he,mul_add,add_mul]
    exact ih.add ig
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity))
  | limit g d _ hv hcost ih =>
    exact .limit (fun k x => g k x - g k (cut a m x)) (fun k => 2*d k*(r/t)^m) ih
      (fun x u y => (hv x u y).sub (hv (cut a m x) u y))
      ((hcost.const_mul _).mul_const _)

theorem Bound.tail [Fintype Y] {f : Table A X Y} (h : Bound t 0 J f C)
    (hr : 1 < r) (hrt : r < t) (a : A) (m : ℕ) :
    Bound r 0 J (fun x => f x - f (cut a m x)) (2*C*(r/t)^m) :=
  h.tail_le hr.le hrt a m

theorem Controlled.tail {f : (Site → A) → ℂ} (h : Controlled t f C)
    (hr : 1 < r) (hrt : r < t) (a : A) (m : ℕ) :
    Controlled r (fun x => f x - f (cut a m x)) (2*C*(r/t)^m) :=
  Bound.tail h hr hrt a m

end UniqueCFT.Report.Polymer
end
