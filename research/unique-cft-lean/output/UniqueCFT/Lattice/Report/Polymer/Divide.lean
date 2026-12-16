module

public import UniqueCFT.Lattice.Report.Polymer.Average
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! Division by a small scalar perturbation, using pointwise
convergence of geometric iteration with a uniform bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

namespace Bound

variable [Fintype Y] {f g : Table A X Y} {b : Table A X Unit}

theorem norm_le (h : Bound r p J f C) (hr : 1 ≤ r)
    (a : Site → A) (x : X) (y : Y) : ‖f a x y‖ ≤ C :=
  (Finset.single_le_sum (f := fun z => ‖f a x z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ y)).trans (h.bound hr a x)

theorem denominator (h : Bound r p J b C) (hr : 1 ≤ r) (hc : C < 1)
    (a : Site → A) (x : X) : 1 + b a x () ≠ 0 := by
  intro he
  have hb := (h.norm_le hr a x ()).trans_lt hc
  rw [show b a x () = -1 from eq_neg_of_add_eq_zero_right he,norm_neg,norm_one] at hb
  exact lt_irrefl _ hb

theorem divide (hg : Bound r p J g C) (hb : Bound r p I b D) (hr : 1 ≤ r)
    (hd : D < 1) (hk : 0 ≤ K) (hc : C + D*K ≤ K)
    (he : ∀ a x y, (1 + b a x ()) * f a x y = g a x y) : Bound r p J f K := by
  let u (n : ℕ) : Table A X Y :=
    fun a x y => f a x y - (-b a x ())^n * f a x y
  have h (n) : Bound r p J (u n) K := by
    induction n with
    | zero =>
      rw [show u 0 = 0 by funext a x y; simp [u]]
      exact Bound.zero.mono hk
    | succ n ih =>
      have hh : u (n+1) = g - Polymer.times b (u n) := by
        funext a x y
        simp only [u,Pi.sub_apply,Polymer.times,← he a x y,pow_succ]
        ring
      rw [hh]
      exact (hg.sub (hb.times ih (zero_le_one.trans hr))).mono hc
  refine .limit u (fun _ => K) h ?_ tendsto_const_nhds
  intro a x y
  have hu := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖-b a x ()‖ < 1 by rw [norm_neg]; exact (hb.norm_le hr a x _).trans_lt hd)
  simpa only [zero_mul,sub_zero] using
    (tendsto_const_nhds (x := f a x y)).sub (hu.mul_const (f a x y))

theorem approach (h : ∀ ε > (0:ℝ), Bound r p J f (C+ε)) : Bound r p J f C := by
  have hs : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine .limit (fun _ => f) (fun n : ℕ => C + 1/((n:ℝ)+1)) (fun _ => h _ (by positivity))
    (fun _ _ _ => tendsto_const_nhds) ?_
  simpa using hs.const_add C

end Bound

end UniqueCFT.Report.Polymer
end
