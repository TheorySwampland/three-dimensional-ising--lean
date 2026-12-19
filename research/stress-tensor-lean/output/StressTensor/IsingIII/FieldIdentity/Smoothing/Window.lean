module

public import StressTensor.IsingIII.RealTime.Average.Graph
public import UniqueCFT.Conformal.Magnetic.TimeDomain
public import UniqueCFT.Conformal.Domain.Mollify

/-! # Time smoothing in shifted energy graphs

For a fixed nonzero time width, derivatives fall on the scalar kernel.
On an already smooth vector they may instead pass through the integral,
which allows the time support to shrink to a point.
-/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open StressTensor.IsingIII.RealTime
open scoped InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {x : E}
    {f : ℝ → ℝ} {h : ℝ}

theorem power_window_commute (hx : SmoothVector U x) (hf : Continuous f)
    (hc : HasCompactSupport f) (h : ℝ) (k : ℕ) :
    (Band.shift U)^[k] (window U f h x) = window U f h ((Band.shift U)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Band.shift,
      energy_smearing U hf hc h (Band.power_smooth hx k).mem, Band.shift]
    exact (map_add (smearing U hf hc h) _ _).symm

theorem continuous_power_window (U : OneParameterUnitaryGroup E)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hh : h ≠ 0) (k : ℕ) :
    Continuous (fun x => (Band.shift U)^[k] (window U f h x)) := by
  induction k generalizing f with
  | zero => exact continuous_window U hf.continuous hc h
  | succ k ih =>
    have hd := (contDiff_infty_iff_deriv.mp hf).2
    let c : ℂ := Complex.I⁻¹ * ((-h⁻¹ : ℝ) : ℂ)
    have he (x : E) : Band.shift U (window U f h x) =
        window U f h x + c • window U (deriv f) h x := by
      rw [Band.shift, energy_window U (hf.of_le (by simp)) hc hh]
      simp only [c, mul_smul, Complex.coe_smul]
    have hp (x : E) : (Band.shift U)^[k + 1] (window U f h x) =
        (Band.shift U)^[k] (window U f h x) +
          c • (Band.shift U)^[k] (window U (deriv f) h x) := by
      have hx := UniqueCFT.Magnetic.smooth_window U hf hc hh x
      have hy := UniqueCFT.Magnetic.smooth_window U hd hc.deriv hh x
      have hs : SmoothVector U (c • window U (deriv f) h x) :=
        (Schur.smoothDomain U).smul_mem c hy
      rw [Function.iterate_succ_apply, he, Average.power_add hx hs, Average.power_smul hy]
    simp_rw [hp]
    exact (ih hf hc).add (continuous_const.smul (ih hd hc.deriv))

theorem power_kernel_tendsto (hx : SmoothVector U x) (k : ℕ) :
    Tendsto (fun n => (Band.shift U)^[k] (window U (Average.kernel n) 1 x))
      atTop (𝓝 ((Band.shift U)^[k] x)) := by
  have ht := Average.kernel_integral (U.continuous ((Band.shift U)^[k] x))
  rw [U.zero, one_apply_eq_self] at ht
  refine ht.congr fun n => ?_
  rw [power_window_commute hx (Average.kernel_smooth n).continuous (Average.kernel_compact n),
    window]
  simp only [one_mul]

end StressTensor.IsingIII.FieldIdentity
