module

public import StressTensor.IsingIII.RealTime.Average.Basic
public import StressTensor.IsingIII.RealTime.Schur.Reconstruction

/-! Smoothing in the conjugation variable gives bounded commutators with
the Stone generator. A single derivative of the input vector is used
only after the conjugation orbit has been differentiated. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Average

open Filter MeasureTheory UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology ContDiff Convolution ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E) (B : E →L[ℂ] E)
    {f : ℝ → ℝ} {x y : E}

theorem orbit_smooth (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : E) :
    ContDiff ℝ ∞ (orbit U (op U B hf.continuous hc) x) := by
  rw [convolution]
  exact hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hf
    ((orbit_continuous U B x).locallyIntegrable (μ := volume))

theorem orbit_derivative (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x : E) :
    HasDerivAt (orbit U (op U B hf.continuous hc) x)
      (op U B hf.continuous_deriv_one hc.deriv x) 0 := by
  rw [convolution, at_zero U B hf.continuous_deriv_one hc.deriv x]
  exact hc.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hf
    ((orbit_continuous U B x).locallyIntegrable (μ := volume)) 0

theorem derivative_of_orbit (hx : x ∈ U.generatorDomain)
    (h : HasDerivAt (orbit U B x) y 0) :
    HasDerivAt (fun t => U.U t (B x)) (B (Complex.I • energy U x) + y) 0 := by
  have hd : HasDerivAt (fun t => U.U (-t) x) (-(Complex.I • energy U x)) 0 := by
    have h₀ : HasDerivAt (fun t => U.U t x) (Complex.I • energy U x) (-(0 : ℝ)) := by
      simpa only [neg_zero] using hasDerivAt_energy U hx
    simpa only [Function.comp_def, neg_smul, one_smul] using
      h₀.scomp (h := fun t : ℝ => -t) 0 (hasDerivAt_id' (0 : ℝ)).neg
  have hq : HasDerivAt (fun t => x - U.U (-t) x) (Complex.I • energy U x) 0 := by
    simpa only [neg_neg] using hd.const_sub x
  have ht := tendsto_orbit_apply U ((B.continuous.tendsto _).comp hq.tendsto_slope_zero)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (ht.add h.tendsto_slope_zero).congr fun t => ?_
  simp only [Function.comp_apply, orbit, zero_add, neg_zero, U.zero, one_apply_eq_self,
    sub_self, sub_zero, ContinuousLinearMap.map_smul_of_tower, map_sub, ← smul_add,
    sub_add_sub_cancel]

theorem energy_op (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hx : x ∈ U.generatorDomain) :
    op U B hf.continuous hc x ∈ U.generatorDomain ∧
      energy U (op U B hf.continuous hc x) = op U B hf.continuous hc (energy U x) +
        Complex.I⁻¹ • op U B hf.continuous_deriv_one hc.deriv x := by
  apply energy_derivative_eq
  rw [smul_add, smul_inv_smul₀ Complex.I_ne_zero, ← map_smul]
  exact derivative_of_orbit U _ hx (orbit_derivative U B hf hc x)

theorem shift_op (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hx : x ∈ U.generatorDomain) :
    Band.shift U (op U B hf.continuous hc x) =
      op U B hf.continuous hc (Band.shift U x) +
        Complex.I⁻¹ • op U B hf.continuous_deriv_one hc.deriv x := by
  rw [Band.shift, (energy_op U B hf hc hx).2, Band.shift, map_add, add_assoc]

theorem smooth (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hx : SmoothVector U x) :
    SmoothVector U (op U B hf.continuous hc x) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f x with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using U.continuous _
  | succ n ih =>
    have h := energy_op U B (hf.of_le (by simp)) hc hx.mem
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_energy_at U h.1 t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t => U.U t (op U B hf.continuous hc x)) =
        fun t => Complex.I • U.U t (energy U (op U B hf.continuous hc x))
      from funext fun t => (hasDerivAt_energy_at U h.1 t).deriv, h.2]
    simp only [map_add, map_smul]
    exact ((ih hf hc (Band.energy_smooth hx)).add
      ((ih (contDiff_infty_iff_deriv.mp hf).2 hc.deriv hx).const_smul
        Complex.I⁻¹)).const_smul Complex.I

end StressTensor.IsingIII.RealTime.Average
end
