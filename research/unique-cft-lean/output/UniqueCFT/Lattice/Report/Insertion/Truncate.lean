module

public import UniqueCFT.Lattice.Report.Projection.Linear
public import UniqueCFT.Lattice.Report.ReverseLimit
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Decompose an exponentially local reading into a series of
successive finite layers. With a slightly weaker exponential rate
the entire residual has a geometric bound in the decay norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)

variable {A : Type} {r s C D : ℝ} {f g : (Site → A) → ℝ}

def trunc (a : A) (f : (Site → A) → ℝ) : ℕ → (Site → A) → ℝ
  | 0 => 0
  | n+1 => f ∘ cut a n

def tail (a : A) (f : (Site → A) → ℝ) (m : ℕ) := f - trunc a f m

def piece (a : A) (f : (Site → A) → ℝ) (m : ℕ) := tail a f m - tail a f (m+1)

theorem trunc_eq (a : A) (f : (Site → A) → ℝ) {m k : ℕ} (hm : m ≤ k+1)
    {x y : Site → A} (he : ∀ j ∈ box k, x j = y j) : trunc a f m x = trunc a f m y := by
  cases m with
  | zero => rfl
  | succ l =>
    exact cut_reads a l f x y fun j hj => he j (mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hj).trans (Nat.le_of_succ_le_succ hm)))

theorem piece_reads (a : A) (f : (Site → A) → ℝ) (m : ℕ) :
    Reads (box m) (piece a f m) := by
  intro x y he
  simp only [piece,tail,Pi.sub_apply,sub_sub_sub_cancel_left]
  rw [trunc_eq a f (Nat.le_succ m) he,trunc_eq a f le_rfl he]

namespace Decay

variable (hf : Decay r C f)

include hf

theorem tail_size (a : A) (m : ℕ) (x : Site → A) :
    |tail a f m x| ≤ C*r^m := by
  cases m with
  | zero => simpa [tail,trunc] using hf.bound x
  | succ m => exact hf.vary m x _ (fun _ hj => (cut_box a m x hj).symm)

theorem tail_decay (hrs : r < s) (hs : s < 1) (a : A) (m : ℕ) :
    Decay s (2*C*(r/s)^m) (tail a f m) := by
  have hr := hf.pos
  have hp := hr.trans hrs
  have hc := hf.nonneg
  have hq : r / s ≤ 1 := (div_le_one hp).mpr hrs.le
  have he (k : ℕ) : C*r^k = C*(r/s)^k*s^k := by
    rw [mul_assoc C,← mul_pow,div_mul_cancel₀ r hp.ne']
  have hu (x : Site → A) : |tail a f m x| ≤ C*(r/s)^m*s^m := (hf.tail_size a m x).trans_eq (he m)
  refine ⟨hp,hs,by positivity,fun x => ?_,?_⟩
  · exact (hu x).trans ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hp.le hs.le)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  intro k x y hxy
  rcases le_total m (k+1) with hm|hm
  · rw [tail,Pi.sub_apply,Pi.sub_apply,trunc_eq a f hm hxy,sub_sub_sub_cancel_right]
    refine (hf.vary k x y hxy).trans ((he _).trans_le ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith : C ≤ 2*C) (pow_le_pow_of_le_one (by positivity) hq hm)
        (by positivity) (by positivity)) (by positivity)
  · refine (abs_sub _ _).trans ((add_le_add (hu x) (hu y)).trans ?_)
    rw [← two_mul,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hs.le hm) (by positivity)

variable [Fintype A] {w : Weight}

theorem bracket_sub (hg : Decay r D g) (hw : w.value^2*r < 1) (a : A) :
    bracket w a (f-g) = bracket w a f - bracket w a g := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using
    (hf.bracket_add (hg.smul (-1)) hw a).trans
      (congrArg (bracket w a f + ·) (hg.bracket_smul hw a (-1)))

theorem truncated (hrs : r < s) (hs : s < 1) (hw : w.value^2*s < 1) (a : A) (l : ℕ) :
    ‖bracket w a f - ∑ m ∈ Finset.range l, bracket w a (piece a f m)‖ ≤
      cost w s * (2*C*(r/s)^l) := by
  have he (m : ℕ) : bracket w a (piece a f m) =
      bracket w a (tail a f m) - bracket w a (tail a f (m+1)) :=
    (hf.tail_decay hrs hs a m).bracket_sub (hf.tail_decay hrs hs a _) hw a
  have hh : ∑ m ∈ Finset.range l, bracket w a (piece a f m) =
      bracket w a f - bracket w a (tail a f l) := by
    induction l with
    | zero => simp [tail,trunc]
    | succ l ih =>
      rw [Finset.sum_range_succ,ih,he,sub_add_sub_cancel]
  rw [hh,sub_sub_cancel]
  exact (hf.tail_decay hrs hs a l).norm_bracket hw a

end Decay
end UniqueCFT.Report.Projection
end
