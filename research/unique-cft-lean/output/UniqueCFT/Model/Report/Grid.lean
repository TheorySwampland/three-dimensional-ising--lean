module

public import UniqueCFT.Lattice.Report.Response.Orbit
public import UniqueCFT.Model.OrbitFixed
public import UniqueCFT.Selection.ChartReadout
import Mathlib.Tactic.Linarith

/-! The actual letter orbit at logarithmic times. A readout takes
a fixed finite window of the current table, without iterating the
update rule further or consulting the underlying spin sample. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Orbit

open Filter QFTModel.Ising3D Selection
open Response.Block (U)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ}

def grid (O : Orbit P s n) (hn : 1 < n) : ChartGrid ℕ where
  time i := Real.log (scale s n i)
  start t := ⌈(t - Real.log s) / Real.log n⌉₊
  step := Real.log n
  step_pos := Real.log_pos (Nat.one_lt_cast.mpr hn)
  shift i k := i + k
  shift_time i k := by
    have hs := (O.state i).pos
    rw [scale_add,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
  start_bound := by
    have hs := O.start_pos
    have ht := Real.log_pos (show (1:ℝ) < n from Nat.one_lt_cast.mpr hn)
    refine ⟨Real.log n,?_⟩
    filter_upwards [eventually_ge_atTop (Real.log s)] with t h
    rw [scale_eq,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hl := (div_le_iff₀ ht).mp (Nat.le_ceil ((t - Real.log s) / Real.log n))
    have hu := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr h) ht.le)) ht
    rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at hu
    constructor <;> linarith only [hl,hu]

def signal (O : Orbit P s n) (m : ℕ) (f : RealTest) (k : ℕ) : ℝ :=
  (O.law m k).mean (fun x =>
    Real.cos ((Real.sqrt ((O.state k).second m))⁻¹ * U m f P.menu.mark x))

theorem time_eq (O : Orbit P s n) (hn : 1 < n) (k : ℕ) :
    (O.grid hn).time k = Real.log (scale s n k) := rfl

theorem shift_eq (O : Orbit P s n) (hn : 1 < n) (i k : ℕ) :
    (O.grid hn).shift i k = i+k := rfl

theorem time_shift (O : Orbit P s n) (hn : 1 < n) (i k : ℕ) :
    (O.grid hn).time (i+k) = (O.grid hn).time i + k * Real.log n :=
  (O.grid hn).shift_time i k

theorem mesh_time (O : Orbit P s n) (hn : 1 < n) (i : ℕ) :
    Real.exp (-(O.grid hn).time i) = mesh s n i := by
  rw [time_eq, Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr (O.state i).pos), mesh]

theorem time_tendsto (O : Orbit P s n) (hn : 1 < n) :
    Tendsto (O.grid hn).time atTop atTop := by
  have ht := tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos
    (show (1:ℝ) < n from Nat.one_lt_cast.mpr hn))
  refine (tendsto_atTop_mono ?_ (tendsto_atTop_add_const_left _ ((O.grid hn).time 0) ht))
  intro k
  simpa only [zero_add] using (O.time_shift hn 0 k).symm.le

end UniqueCFT.Report.Orbit
end
