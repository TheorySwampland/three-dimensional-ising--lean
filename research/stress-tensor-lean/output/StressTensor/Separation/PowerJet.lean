module

public import StressTensor.Separation.Angular
public import StressTensor.Separation.Elimination
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Harmonic extraction by varying a real displacement in a plane.
A radial power times one angular character splits into the product
of two binomial factors, with opposite angular arguments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter
open scoped Topology ComplexConjugate

/-- Restriction of a complex power to a real line through 1. -/
def factor (a : ℝ) (w : ℂ) (t : ℝ) := (1 + (t : ℂ) * w) ^ (a : ℂ)

private def line (w : ℂ) : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight w

private theorem factor_series (a : ℝ) (w : ℂ) :
    HasFPowerSeriesAt (factor a w)
      (((binomialSeries ℂ (a : ℂ)).restrictScalars ℝ).compContinuousLinearMap (line w)) 0 := by
  have H := (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := (a : ℂ))).restrictScalars (𝕜 := ℝ)
  have H' : HasFPowerSeriesAt (fun z : ℂ => (1+z)^(a:ℂ))
      ((binomialSeries ℂ (a : ℂ)).restrictScalars ℝ) (line w 0) := by rw [map_zero]; exact H
  exact H'.compContinuousLinearMap (u := line w)

theorem factor_analytic (a : ℝ) (w : ℂ) : AnalyticAt ℝ (factor a w) 0 :=
  ⟨_, factor_series a w⟩

theorem factor_derivative (a : ℝ) (w : ℂ) (m : ℕ) :
    iteratedDeriv m (factor a w) 0 = m.factorial * (coeff a m * w ^ m) := by
  obtain ⟨_, h⟩ := factor_series a w
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h.factorial_smul 1 m, nsmul_eq_mul]
  change _ * ((binomialSeries ℂ (a : ℂ)) m (fun _ => line w 1)) = _
  rw [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq]
  simp [line, coeff]

theorem wave_pow (k : ℤ) (n : ℕ) (t : ℝ) :
    (wave k t) ^ n = wave ((n : ℤ) * k) t := by
  rw [wave, ← Complex.exp_natCast_mul, wave]
  push_cast
  ring_nf

/-- All derivatives are real derivatives. In the m-th derivative, only
the Leibniz term placing every derivative on the first factor contributes
to frequency m. -/
theorem factor_extract (a b : ℝ) (m : ℕ) :
    extract m (fun θ => iteratedDeriv m
      (factor a (wave 1 θ) * factor b (wave (-1) θ)) 0) =
      m.factorial * coeff a m := by
  let f (j : ℕ) (θ : ℝ) := (m.choose j : ℂ) *
    iteratedDeriv j (factor a (wave 1 θ)) 0 *
    iteratedDeriv (m-j) (factor b (wave (-1) θ)) 0
  have he (θ) : iteratedDeriv m (factor a (wave 1 θ) * factor b (wave (-1) θ)) 0 =
      ∑ j ∈ Finset.range (m+1), f j θ :=
    iteratedDeriv_mul (factor_analytic _ _).contDiffAt (factor_analytic _ _).contDiffAt
  have hterm (j : ℕ) :
      extract m (f j) =
        (m.choose j : ℂ) * (j.factorial * coeff a j) * ((m-j).factorial * coeff b (m-j)) *
          (if ((j : ℤ) - (↑(m-j) : ℤ)) = m then 1 else 0) := by
    let c := (m.choose j : ℂ) * (j.factorial * coeff a j) * ((m-j).factorial * coeff b (m-j))
    have hf : f j = fun θ => c * wave ((j : ℤ) - ↑(m-j)) θ := by
      funext θ
      simp only [f, c, factor_derivative, wave_pow, mul_one, mul_neg, sub_eq_add_neg, wave_add]
      ring
    rw [hf, extract_const_mul, extract_wave]
  simp_rw [he]
  rw [extract_sum _ _ f, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
  · simp [hterm]
  · intro j hj hne
    rw [hterm, ite_eq_right (by omega : (j : ℤ) - ↑(m-j) ≠ m), mul_zero]

/-- A polar monomial in the cut plane. -/
def angularPower (s : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  ((‖z‖ ^ s : ℝ) : ℂ) * wave k (Complex.arg z)

theorem angularPower_factor (s : ℝ) (k : ℤ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    angularPower s k z =
      z ^ (((s + k) / 2 : ℝ) : ℂ) * (conj z) ^ (((s - k) / 2 : ℝ) : ℂ) := by
  have hn := Complex.slitPlane_ne_zero hz
  rw [angularPower, wave, Real.rpow_def_of_pos (norm_pos_iff.mpr hn), Complex.ofReal_exp,
    ← Complex.exp_add, Complex.cpow_def_of_ne_zero hn,
    Complex.cpow_def_of_ne_zero (by simpa using hn : conj z ≠ 0), ← Complex.exp_add,
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hz), Complex.log]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem angularPower_line (s : ℝ) (k : ℤ) (θ : ℝ) :
    (fun t : ℝ => angularPower s k (1 + (t : ℂ) * wave 1 θ)) =ᶠ[𝓝 0]
      factor ((s+k)/2) (wave 1 θ) * factor ((s-k)/2) (wave (-1) θ) := by
  have hc : Continuous (fun t : ℝ => 1 + (t : ℂ) * wave 1 θ) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds
    (by simp : 1 + ((0:ℝ) : ℂ) * wave 1 θ ∈ Complex.slitPlane))] with t ht
  rw [angularPower_factor s k ht, Pi.mul_apply, factor, factor]
  simp [wave, ← Complex.exp_conj, neg_mul]

theorem angularPower_extract (s : ℝ) (k : ℤ) (m : ℕ) :
    extract m (fun θ => iteratedDeriv m
      (fun t : ℝ => angularPower s k (1 + (t : ℂ) * wave 1 θ)) 0) =
      m.factorial * coeff ((s+k)/2) m := by
  simp_rw [(angularPower_line s k _).iteratedDeriv_eq m]
  exact factor_extract _ _ _

end StressTensor.Separation
end
