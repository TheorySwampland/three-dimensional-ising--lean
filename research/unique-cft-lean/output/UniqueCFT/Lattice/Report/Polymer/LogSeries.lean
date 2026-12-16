module

public import UniqueCFT.Lattice.Report.Polymer.Scalar
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The logarithmic series in the rooted table norm. For a correction
of norm at most one half, the whole principal logarithm costs at most
one. The finite geometric majorant also covers a vanishing correction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.Controlled

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A : Type} {r C : ℝ} {f : (Site → A) → ℂ}

theorem power_succ (h : Controlled r f C) (hr : 0 ≤ r) (n : ℕ) :
    Controlled r (fun x => (f x)^(n+1)) (C^(n+1)) := by
  induction n with
  | zero => simpa only [Nat.zero_add,pow_one] using h
  | succ n ih =>
    rw [pow_succ C (n+1)]
    simpa only [Pi.mul_def,← pow_succ] using ih.mul h hr

theorem log_one_sub (h : Controlled r f (1/2)) (hr : 1 ≤ r) :
    Controlled r (fun x => Complex.log (1 - f x)) 1 := by
  let a := fun (n : ℕ) (x : Site → A) => f x^(n+1) / ((n:ℂ)+1)
  have ha (n : ℕ) : Controlled r (a n) ((1/2)^(n+1)) := by
    have hc : ‖((n:ℂ)+1)⁻¹‖ ≤ 1 := by
      rw [norm_inv,← Nat.cast_succ,Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
    have he : a n = ((n:ℂ)+1)⁻¹ • (fun x => f x^(n+1)) :=
      funext fun _ => (inv_mul_eq_div _ _).symm
    rw [he]
    exact ((h.power_succ (zero_le_one.trans hr) n).smul _).mono
      (mul_le_of_le_one_left (by positivity) hc)
  let S := fun (n : ℕ) (x : Site → A) => ∑ k ∈ Finset.range n, a k x
  have hs (n : ℕ) : Controlled r (S n) (1-(1/2)^n) := by
    induction n with
    | zero =>
      rw [pow_zero,sub_self,show S 0 = 0 by funext; simp [S]]
      exact zero
    | succ n ih =>
      have he : S (n+1) = S n + a n := funext fun _ => Finset.sum_range_succ _ _
      rw [he]
      exact (ih.add (ha n)).mono (by rw [pow_succ]; exact le_of_eq (by ring))
  have hh : Controlled r (fun x => -Complex.log (1 - f x)) 1 := by
    refine Controlled.limit S (fun _ => 1) (fun n => (hs n).mono
      (sub_le_self _ (by positivity))) ?_ tendsto_const_nhds
    intro x
    exact (Complex.hasSum_taylorSeries_neg_log' ((h.norm_le hr x).trans_lt
      (by norm_num : (1:ℝ)/2 < 1))).tendsto_sum_nat
  simpa only [Pi.neg_def,neg_neg] using hh.neg

end UniqueCFT.Report.Polymer.Controlled
end
