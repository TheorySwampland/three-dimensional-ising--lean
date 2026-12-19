module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv

/-! Oscillatory integration with physical angular frequency. Integrability
of the derivatives replaces endpoint hypotheses. The decay estimate
includes zero frequency, as needed on the diagonal of the band matrix. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Oscillation

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace

def wave (ξ t : ℝ) : ℂ := Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))

theorem norm_wave (ξ t : ℝ) : ‖wave ξ t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem wave_deriv (ξ t : ℝ) :
    HasDerivAt (wave ξ) (Complex.I * ξ * wave ξ t) t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  simpa only [wave, mul_one, mul_comm (Complex.I * (ξ : ℂ)) (Complex.exp _)] using!
    (h.const_mul (Complex.I * (ξ : ℂ))).cexp

variable {g : ℝ → ℂ} {N : ℕ}

theorem integrable_wave (ξ : ℝ) (hg : Integrable g) : Integrable (wave ξ * g) := by
  have hc : Continuous (wave ξ) := continuous_iff_continuousAt.mpr
    fun t => (wave_deriv ξ t).continuousAt
  refine hg.norm.mono' (hc.aestronglyMeasurable.mul hg.1) ?_
  exact Eventually.of_forall fun t => by simp [norm_wave]

theorem parts (ξ : ℝ) (hd : Differentiable ℝ g) (hg : Integrable g)
    (hg' : Integrable (deriv g)) :
    (∫ t, wave ξ t * deriv g t) = -(Complex.I * ξ) * ∫ t, wave ξ t * g t := by
  let c : ℂ := Complex.I * ξ
  have hi := integrable_wave ξ hg
  have hi' : Integrable ((fun t => c * wave ξ t) * g) := by
    simpa only [Pi.mul_def, mul_assoc] using hi.const_mul c
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (u := wave ξ) (v := g)
    (u' := fun t => c * wave ξ t) (fun x _ => wave_deriv ξ x)
    (fun x _ => (hd x).hasDerivAt) (integrable_wave ξ hg') hi' hi]
  simp only [mul_assoc c, integral_const_mul, neg_mul, c]

theorem iterated_parts (ξ : ℝ) (hg : ContDiff ℝ ∞ g)
    (hi : ∀ k ≤ N, Integrable (iteratedDeriv k g)) :
    (∫ t, wave ξ t * iteratedDeriv N g t) =
      (-(Complex.I * ξ)) ^ N * ∫ t, wave ξ t * g t := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hd := (hg.of_le (by simp) : ContDiff ℝ (N+1 : ℕ) g).differentiable_iteratedDeriv' N
    have ht := hi (N+1) le_rfl
    rw [iteratedDeriv_succ] at ht ⊢
    rw [parts ξ hd (hi N (Nat.le_succ _)) ht, ih fun k hk => hi k (Nat.le_succ_of_le hk),
      pow_succ', mul_assoc]

theorem power_bound (ξ : ℝ) (hg : ContDiff ℝ ∞ g)
    (hi : ∀ k ≤ N, Integrable (iteratedDeriv k g)) :
    |ξ| ^ N * ‖∫ t, wave ξ t * g t‖ ≤ ∫ t, ‖iteratedDeriv N g t‖ := by
  have hb := norm_integral_le_integral_norm (μ := volume) (fun t => wave ξ t * iteratedDeriv N g t)
  rw [iterated_parts ξ hg hi] at hb
  simpa only [norm_mul, norm_pow, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    norm_wave, one_mul] using hb

/-- The same bound at order zero and order N suffices throughout the
transition between the diagonal and the off-diagonal region. -/
theorem decay_of_bound (ξ : ℝ) (hg : ContDiff ℝ ∞ g)
    (hi : ∀ k ≤ N, Integrable (iteratedDeriv k g)) {B : ℝ}
    (hb₀ : (∫ t, ‖g t‖) ≤ B) (hbN : (∫ t, ‖iteratedDeriv N g t‖) ≤ B) :
    ‖∫ t, wave ξ t * g t‖ ≤ 2 ^ N * B / (1 + |ξ|) ^ N := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  by_cases hξ : |ξ| ≤ 1
  · have h₀ : ‖∫ t, wave ξ t * g t‖ ≤ ∫ t, ‖g t‖ := by
      simpa only [norm_mul, norm_wave, one_mul] using
        norm_integral_le_integral_norm (fun t => wave ξ t * g t)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1 + |ξ| ≤ 2) _)
      (h₀.trans hb₀) (norm_nonneg _) (by positivity)
  have ht := pow_le_pow_left₀ (by positivity) (by linarith : 1 + |ξ| ≤ 2 * |ξ|) N
  rw [mul_pow] at ht
  refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((power_bound ξ hg hi).trans hbN) (by positivity)

theorem decay (ξ : ℝ) (hg : ContDiff ℝ ∞ g)
    (hi : ∀ k ≤ N, Integrable (iteratedDeriv k g)) :
    ‖∫ t, wave ξ t * g t‖ ≤
      2 ^ N * ((∫ t, ‖g t‖) + ∫ t, ‖iteratedDeriv N g t‖) / (1 + |ξ|) ^ N :=
  decay_of_bound ξ hg hi (le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _))
    (le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _))

theorem compact_integrable (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (k : ℕ) :
    Integrable (iteratedDeriv k g) := by
  apply (hg.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport
  induction k with
  | zero => simpa using hc
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem compact_decay (ξ : ℝ) (N : ℕ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ‖∫ t, wave ξ t * g t‖ ≤
      2 ^ N * ((∫ t, ‖g t‖) + ∫ t, ‖iteratedDeriv N g t‖) / (1 + |ξ|) ^ N :=
  decay ξ hg (fun k _ => compact_integrable hg hc k)

end StressTensor.IsingIII.RealTime.Oscillation
end
