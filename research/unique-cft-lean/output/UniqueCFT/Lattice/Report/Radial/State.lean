module

public import UniqueCFT.Analysis.LpBox
public import UniqueCFT.Lattice.Report.LogRatio
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A compact set in a Banach space for the actual single-cell
specifications. The coordinates are successive changes of a rooted
log-ratio when one more layer is revealed, with exponential weights.
The estimates are uniform over every admissible instrument and width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open Instrument (overwrite)
open scoped Topology ENNReal Classical

namespace Radial

structure Weight where
  value : ℝ
  lo : 1 < value
  hi : value * (3/4) < 1

theorem Weight.pos (w : Weight) : 0 < w.value := zero_lt_one.trans w.lo

def standard : Weight := ⟨5/4,by norm_num,by norm_num⟩

abbrev Table (A : Type) (n : ℕ) := ↥(around 0 n) → A

abbrev Space (A : Type) [Fintype A] := lp (fun n => Table A n → ℝ) ∞

variable {A : Type} (a : A)

def pin (n : ℕ) (y : Table A n) : Site → A := overwrite (around 0 n) (fun _ => a) y

def cut (n : ℕ) (x : Site → A) : Site → A := pin a n ((around 0 n).restrict x)

theorem cut_eq {n : ℕ} (x : Site → A) {j : Site} (hj : j ∈ around 0 n) :
    cut a n x j = x j := by
  simp [cut,pin,overwrite,hj]

theorem cut_cut {n m : ℕ} (x : Site → A) (h : m ≤ n) :
    cut a m (cut a n x) = cut a m x := by
  unfold cut
  congr 1
  funext j
  exact cut_eq a x (mem_around.mpr ((mem_around.mp j.property).trans h))

/-- Successive radial increments of an arbitrary rooted function. -/
def layer (q : (Site → A) → ℝ) : ∀ n, Table A n → ℝ
  | 0, y => q (pin a 0 y)
  | n+1, y => q (pin a (n+1) y) - q (cut a n (pin a (n+1) y))

end Radial

open Radial

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ}

namespace Protocol

variable (P) (w : Weight)

/-- The common envelope does not depend on the size of the table. -/
def envelope : ℕ → ℝ
  | 0 => |Real.log (P.menu.floor / 2)|
  | n+1 => w.value^(n+1) * (2 * (P.tail n / (P.menu.floor / 2)))

theorem envelope_nonneg (n : ℕ) : 0 ≤ P.envelope w n := by
  cases n with
  | zero => exact abs_nonneg _
  | succ n =>
    have := P.menu.pos
    have := w.pos
    have := P.tail_nonneg n
    rw [envelope]
    positivity

theorem envelope_limit : Tendsto (P.envelope w) atTop (𝓝 0) := by
  let m := P.menu.floor / 2
  have hm : 0 < m := half_pos P.menu.pos
  let C := w.value * (2 * ((1 + Fintype.card P.menu.A : ℝ) * (216 * 2^6 / m) / m))
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg w.pos.le (by norm_num : (0:ℝ) ≤ 3/4)) w.hi).const_mul C
  rw [mul_zero] at h
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply squeeze_zero' (.of_forall fun _ => P.envelope_nonneg w _) _ h
  filter_upwards [P.tail_geometric] with n hn
  rw [envelope]
  have hw := w.pos
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hn hm.le) (by norm_num : (0:ℝ) ≤ 2))
    (pow_nonneg hw.le (n+1))).trans_eq ?_
  unfold C m
  rw [mul_pow]
  ring

def region : Set (Space P.menu.A) :=
  {f | ∀ n, ‖f n‖ ≤ P.envelope w n}

theorem region_compact : IsCompact (P.region w) :=
  LpBox.compact (P.envelope_limit w)

end Protocol

namespace Allowed

variable (W : Allowed P s) (w : Weight) (a : P.menu.A)

theorem layer_bound (n : ℕ) :
    ‖fun y : Table P.menu.A n => w.value^n * layer a (W.q a) n y‖ ≤ P.envelope w n := by
  apply (pi_norm_le_iff_of_nonneg (P.envelope_nonneg w n)).mpr
  intro y
  rw [Real.norm_eq_abs]
  cases n with
  | zero =>
    rw [pow_zero,one_mul,layer,Protocol.envelope]
    exact (W.q_le _ _).trans (neg_le_abs _)
  | succ n =>
    rw [abs_mul,abs_of_nonneg (pow_nonneg w.pos.le _),layer,Protocol.envelope]
    exact mul_le_mul_of_nonneg_left
      (W.q_variation a (fun _ hj => (cut_eq a _ hj).symm)) (pow_nonneg w.pos.le _)

def radial : Space P.menu.A :=
  LpBox.bounded (P.envelope_limit w) (W.layer_bound w a)

theorem radial_apply (n : ℕ) (y : Table P.menu.A n) :
    W.radial w a n y = w.value^n * layer a (W.q a) n y := rfl

theorem radial_mem : W.radial w a ∈ P.region w := W.layer_bound w a

end Allowed
end UniqueCFT.Report
end
