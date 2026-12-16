module

public import UniqueCFT.Lattice.Report.Restart.Residual
public import UniqueCFT.Lattice.Report.Restart.Noise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reference gains cancel the magnetic component exactly.
The signed determinant estimate then applies to the difference at
the two instruments, with its own small variance as the prefactor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter
open Seam (cell)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {D B : ℝ} {W V : Allowed P s}

def laws (W : Allowed P s) (n : ℕ) (σ : SpinConfiguration) (i : Index n) :=
  (W.copies i.val).kernel σ

def weights (n : ℕ) (f : RealTest) (i : Index n) := weight n f i.val

def factor (W : Allowed P s) (n : ℕ) := W.referenceGain n / (n:ℝ)^3

def signal (W : Allowed P s) (n : ℕ) (f : RealTest) (σ : SpinConfiguration) :=
  factor W n * bias (laws W n σ) P.menu.mark (weights n f)

theorem bias_eq (W : Allowed P s) (n : ℕ) (f : RealTest) (σ : SpinConfiguration) :
    bias (laws W n σ) P.menu.mark (weights n f) =
      sample s (cell n 0) (weight n f) (mark W) σ := by
  unfold bias laws weights
  simp only [fun i => W.reportAt.stationary i σ]
  exact Finset.sum_coe_sort (cell n 0)
    (fun i => weight n f i * shiftReading (s • i) (mark W) σ)

theorem signal_local (W : Allowed P s) (n : ℕ) (f : RealTest) :
    SpinLocal ((cell n 0).biUnion fun i =>
      ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.translate (s • i) (box s))
      (signal W n f) := by
  intro σ τ h
  rw [signal,signal,bias_eq,bias_eq]
  exact congrArg (factor W n * ·) (sample_local s (cell n 0) (weight n f) (mark_local W) σ τ h)

theorem signal_delta (W V : Allowed P s) (hn : 0 < n) (hu : 0 < unit ν p (s*n))
    (f : RealTest) (σ : SpinConfiguration) :
    signal W n f σ - signal V n f σ =
      arm ν (s*n) / (unit ν p (s*n) * strength W * strength V) *
        (coarseFactor ν s n * sample s (cell n 0) (weight n f) (cancel W V) σ) := by
  have he : sample s (cell n 0) (weight n f) (cancel W V) σ =
      strength V * sample s (cell n 0) (weight n f) (mark W) σ -
      strength W * sample s (cell n 0) (weight n f) (mark V) σ := by
    simp only [sample,shiftReading,cancel,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hw := strength_pos W
  have hv := strength_pos V
  have ha := arm_pos ν (s*n)
  simp only [signal,bias_eq,he,factor,coarseFactor]
  rw [show W.referenceGain n = arm ν s / (strength W * unit ν p (s*n)) from rfl,
    show V.referenceGain n = arm ν s / (strength V * unit ν p (s*n)) from rfl]
  field_simp

theorem signal_factor (W V : Allowed P s) (hu : 0 < unit ν p (s*n)) (hB : 0 < B)
    (hb : (arm ν (s*n))^2 ≤ B * (unit ν p (s*n))^2) :
    (arm ν (s*n) / (unit ν p (s*n) * strength W * strength V))^2 ≤ B / P.menu.low^4 := by
  have hw := strength_pos W
  have hv := strength_pos V
  have hc := P.menu.nonzero
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : P.menu.low^4 ≤ (strength W * strength V)^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq P.menu.low]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (strength_lower W) (strength_lower V) hc.le hw.le) _
  exact (mul_le_mul hb hh (by positivity) (by positivity)).trans_eq (by ring)

theorem Close.signal_square (h : Close W V D) (hd : 0 < D)
    (Q : Parameter ν P.L) (hn : 0 < n) (f : RealTest)
    (hu : 0 < unit ν p (s*n)) (hB : 0 < B)
    (hb : (arm ν (s*n))^2 ≤ B * (unit ν p (s*n))^2) :
    (∫ σ, (signal W n f σ - signal V n f σ)^2 ∂ν.val.toMeasure) ≤
      B / P.menu.low^4 * (27 * Q.rowConstant * (supBound f)^2 * (2*P.K)^2) *
        (n:ℝ)^(-Q.exponent) * D^2 := by
  have hk := P.magnetic.positive
  have hc := P.menu.nonzero
  have hq := Q.sample_bound W.pos hn (cell_subset n) (fun i _ => weight_le n f i)
    (show 0 ≤ supBound f from apply_nonneg _ _) (cancel_local W V) (cancel_zero W V)
    (cancel_centered W V) (by positivity : 0 < 2*P.K*D) (h.cancel_bound hd)
  simp_rw [signal_delta W V hn hu f]
  simp only [mul_pow,integral_const_mul] at hq ⊢
  apply (mul_le_mul (signal_factor W V hu hB hb) hq
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) (by positivity)).trans_eq
  ring

end UniqueCFT.Report.Restart
end
