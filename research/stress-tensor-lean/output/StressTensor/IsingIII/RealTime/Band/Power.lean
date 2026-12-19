module

public import StressTensor.IsingIII.RealTime.Band.Oscillation
import Mathlib.Tactic.Module

/-! The graph norm of a power of the shifted Hamiltonian is equivalent
to the square-sum of the corresponding polynomially weighted bands.
Both estimates use the actual generator on its smooth domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open scoped Real InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {n : ℕ} {x : E} {f g : TestLine}

/-- The shifted Stone generator. Estimates use this map only on its domain. -/
def shift (U : OneParameterUnitaryGroup E) (x : E) := x + energy U x

/-- A single squared contribution to the order-k graph norm. -/
def weight (U : OneParameterUnitaryGroup E) (k : ℕ) (x : E) (n : ℕ) : ℝ :=
  (((n : ℝ) + 1)^k * ‖proj U n x‖)^2

theorem weight_nonneg (U : OneParameterUnitaryGroup E) (k : ℕ) (x : E) (n : ℕ) :
    0 ≤ weight U k x n := sq_nonneg _

theorem energy_smooth (hx : SmoothVector U x) : SmoothVector U (energy U x) := by
  have hv : ContDiff ℝ ∞ (fun t => U.U t (velocity U x)) := hx.velocity_mem
  simpa only [SmoothVector, velocity, map_smul, inv_smul_smul₀ Complex.I_ne_zero] using
    hv.const_smul (Complex.I⁻¹)

theorem shift_smooth (hx : SmoothVector U x) : SmoothVector U (shift U x) := by
  unfold SmoothVector shift
  simp only [map_add]
  exact hx.add (energy_smooth hx)

theorem power_smooth (hx : SmoothVector U x) (k : ℕ) :
    SmoothVector U ((shift U)^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact shift_smooth ih

theorem shift_mem (hU : PositiveSpectrum U) (hx : x ∈ space U n) :
    shift U x ∈ space U n :=
  (space U n).add_mem hx (energy_mem hU hx)

theorem power_mem (hU : PositiveSpectrum U) (hx : x ∈ space U n) (k : ℕ) :
    (shift U)^[k] x ∈ space U n := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact shift_mem hU ih

theorem proj_energy (hx : x ∈ U.generatorDomain) (n : ℕ) :
    proj U n (energy U x) = energy U (proj U n x) :=
  ((proj_time U n).preserves_energy hx).2.symm

theorem proj_shift (hx : x ∈ U.generatorDomain) (n : ℕ) :
    proj U n (shift U x) = shift U (proj U n x) := by
  rw [shift, map_add, proj_energy hx, shift]

theorem proj_power (hx : SmoothVector U x) (n k : ℕ) :
    proj U n ((shift U)^[k] x) = (shift U)^[k] (proj U n x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      proj_shift (power_smooth hx k).mem, ih]

theorem energy_upper (hU : PositiveSpectrum U) (hx : x ∈ space U n) :
    ‖energy U x‖ ≤ ((n : ℝ)+1) * ‖x‖ := by
  have hd := center_bound hU hx le_rfl (le_add_of_nonneg_right zero_le_one)
  refine (norm_le_norm_add_norm_sub (((n : ℝ) : ℂ) • x) _).trans
    ((add_le_add le_rfl hd).trans_eq ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), add_mul, one_mul]

theorem shift_lower (hU : PositiveSpectrum U) (hx : x ∈ space U n) :
    ((n : ℝ) + 1) * ‖x‖ ≤ ‖shift U x‖ := by
  have hd := center_bound hU hx (le_add_of_nonneg_right zero_le_one) le_rfl
  have he : (((n : ℝ) + 2 : ℝ) : ℂ) • x - shift U x =
      (((n : ℝ) + 1 : ℝ) : ℂ) • x - energy U x := by
    unfold shift
    push_cast
    module
  have hm := (norm_sub_norm_le _ _).trans (he ▸ hd : ‖(((n : ℝ) + 2 : ℝ) : ℂ) • x -
    shift U x‖ ≤ ‖x‖)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 2)] at hm
  linarith

theorem shift_upper (hU : PositiveSpectrum U) (hx : x ∈ space U n) :
    ‖shift U x‖ ≤ ((n : ℝ) + 2) * ‖x‖ := by
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (energy_upper hU hx)).trans_eq ?_)
  ring

theorem power_lower (hU : PositiveSpectrum U) (hx : x ∈ space U n) (k : ℕ) :
    ((n : ℝ) + 1)^k * ‖x‖ ≤ ‖(shift U)^[k] x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
      (shift_lower hU (power_mem hU hx k))

theorem power_upper (hU : PositiveSpectrum U) (hx : x ∈ space U n) (k : ℕ) :
    ‖(shift U)^[k] x‖ ≤ ((n : ℝ) + 2)^k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (shift_upper hU (power_mem hU hx k)).trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem weight_lower (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k n : ℕ) :
    weight U k x n ≤ ‖proj U n ((shift U)^[k] x)‖^2 := by
  rw [proj_power hx, weight]
  exact pow_le_pow_left₀ (by positivity) (power_lower hU (proj_mem U n x) k) 2

theorem weight_upper (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k n : ℕ) :
    ‖proj U n ((shift U)^[k] x)‖^2 ≤ ((2 : ℝ)^k)^2 * weight U k x n := by
  rw [proj_power hx, weight, ← mul_pow, ← mul_assoc, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (power_upper hU (proj_mem U n x) k).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) k) (norm_nonneg _))

theorem weight_summable (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k : ℕ) :
    Summable (weight U k x) :=
  Summable.of_nonneg_of_le (weight_nonneg U k x) (weight_lower hU hx k)
    (parseval hU ((shift U)^[k] x)).summable

theorem weight_le (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k : ℕ) :
    (∑' n, weight U k x n) ≤ ‖(shift U)^[k] x‖^2 := by
  have hp := parseval hU ((shift U)^[k] x)
  exact ((weight_summable hU hx k).tsum_le_tsum (weight_lower hU hx k) hp.summable).trans_eq
    hp.tsum_eq

theorem shift_le (hU : PositiveSpectrum U) (hx : SmoothVector U x) (k : ℕ) :
    ‖(shift U)^[k] x‖^2 ≤ ((2 : ℝ)^k)^2 * ∑' n, weight U k x n := by
  have hp := parseval hU ((shift U)^[k] x)
  rw [← hp.tsum_eq, ← tsum_mul_left]
  exact hp.summable.tsum_le_tsum (weight_upper hU hx k)
    ((weight_summable hU hx k).mul_left _)

end StressTensor.IsingIII.RealTime.Band
end
