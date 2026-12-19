module

public import StressTensor.IsingIII.RealTime.Average.Smooth
import Mathlib.Tactic.NormNum

/-! A positive Stone generator gives an increasing scale of graph
norms. The lossless bound for a smooth time average uses only the
operator norm and the binomially weighted L¹ norms of the test
derivatives up to the chosen order. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Average

open Filter MeasureTheory UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology ContDiff Convolution ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E) (B : E →L[ℂ] E)
    {f : ℝ → ℝ} {x y : E}

section Power

variable {U}

theorem power_add (hx : SmoothVector U x) (hy : SmoothVector U y) (m : ℕ) :
    (Band.shift U)^[m] (x+y) = (Band.shift U)^[m] x + (Band.shift U)^[m] y := by
  have he {v w : E} (hv : SmoothVector U v) (hw : SmoothVector U w) :
      v+w ∈ U.generatorDomain ∧ energy U (v+w) = energy U v + energy U w := by
    apply energy_derivative_eq
    simp only [map_add, smul_add]
    exact (hasDerivAt_energy U hv.mem).fun_add (hasDerivAt_energy U hw.mem)
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, Band.shift,
      (he (Band.power_smooth hx m) (Band.power_smooth hy m)).2, add_add_add_comm]

theorem power_smul (hx : SmoothVector U x) (c : ℂ) (m : ℕ) :
    (Band.shift U)^[m] (c • x) = c • (Band.shift U)^[m] x := by
  have he {v : E} (hv : SmoothVector U v) :
      c • v ∈ U.generatorDomain ∧ energy U (c • v) = c • energy U v := by
    apply energy_derivative_eq
    simp only [map_smul, smul_comm Complex.I c]
    exact (hasDerivAt_energy U hv.mem).const_smul c
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, Band.shift,
      (he (Band.power_smooth hx m)).2, smul_add]

theorem shift_mono (hU : PositiveSpectrum U) (hx : SmoothVector U x) :
    ‖x‖ ≤ ‖Band.shift U x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Band.shift, norm_add_sq (𝕜 := ℂ)]
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (energy_nonneg_of_heat (groupHeat hU) hx.mem))) (sq_nonneg _)

theorem power_mono (hU : PositiveSpectrum U) (hx : SmoothVector U x) :
    Monotone (fun m : ℕ => ‖(Band.shift U)^[m] x‖) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [Function.iterate_succ_apply']
  exact shift_mono hU (Band.power_smooth hx m)

end Power

/-- Pascal recursion for ∑ⱼ binom(m,j) ‖f⁽ʲ⁾‖₁. -/
def cost : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => ∫ t, |f t|
  | m+1, f => cost m f + cost m (deriv f)

theorem cost_nonneg (m : ℕ) (f : ℝ → ℝ) : 0 ≤ cost m f := by
  induction m generalizing f with
  | zero => exact integral_nonneg fun t => abs_nonneg (f t)
  | succ m ih => exact add_nonneg (ih f) (ih (deriv f))

theorem graph_bound (hU : PositiveSpectrum U) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hx : SmoothVector U x) (m : ℕ) :
    ‖(Band.shift U)^[m] (op U B hf.continuous hc x)‖ ≤
      cost m f * ‖B‖ * ‖(Band.shift U)^[m] x‖ := by
  induction m generalizing f x with
  | zero => exact estimate U B hf.continuous hc x
  | succ m ih =>
    have hd := (contDiff_infty_iff_deriv.mp hf).2
    have hg := smooth U B hd hc.deriv hx
    have hi : SmoothVector U (Complex.I⁻¹ • op U B hd.continuous hc.deriv x) :=
      (Schur.smoothDomain U).smul_mem Complex.I⁻¹ hg
    rw [Function.iterate_succ_apply, shift_op U B (hf.of_le (by simp)) hc hx.mem,
      power_add (smooth U B hf hc (Band.shift_smooth hx)) hi, power_smul hg, cost,
      add_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (ih hf hc (Band.shift_smooth hx)) ?_)
    rw [norm_smul, norm_inv, Complex.norm_I, inv_one, one_mul]
    exact (ih hd hc.deriv hx).trans (mul_le_mul_of_nonneg_left
      (power_mono hU hx (Nat.le_succ m))
      (mul_nonneg (cost_nonneg m (deriv f)) (norm_nonneg _)))

end StressTensor.IsingIII.RealTime.Average
end
