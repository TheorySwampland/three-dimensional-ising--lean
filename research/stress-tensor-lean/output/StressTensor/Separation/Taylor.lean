module

public import StressTensor.Separation.RadialCoefficient
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith

/-! Real Taylor coefficients and their products with arbitrary nonnegative
radial powers. This includes the nonintegral levels of the Ising tangent. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter Metric
open scoped Topology ContDiff

def jet (n : ℕ) (f : ℝ → ℂ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

theorem negligible_product {n : ℝ} {f g : ℝ → ℂ} {L : ℂ}
    (hf : f ∈ negligible n) (hg : Tendsto g (𝓝[>] 0) (𝓝 L)) :
    (fun r => g r * f r) ∈ negligible n := by
  apply negligible_iff.mpr
  simpa only [mul_div_assoc, mul_zero] using hg.mul (negligible_iff.mp hf)

theorem radial_sum {ι : Type*} (n : ℝ) (s : Finset ι) (f : ι → ℝ → ℂ) :
    radialCoefficient n (fun r => ∑ i ∈ s, f i r) =
      ∑ i ∈ s, radialCoefficient n (f i) := by
  rw [← map_sum]
  exact congrArg (radialCoefficient n) (by funext; simp)

theorem radial_const_mul (n : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    radialCoefficient n (fun r => a * f r) = a * radialCoefficient n f :=
  (radialCoefficient n).map_smul a f

theorem radial_mul_const (n : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    radialCoefficient n (fun r => f r * a) = radialCoefficient n f * a := by
  simpa only [mul_comm a] using radial_const_mul n a f

theorem radial_add (n : ℝ) (f g : ℝ → ℂ) :
    radialCoefficient n (fun r => f r + g r) =
      radialCoefficient n f + radialCoefficient n g := map_add _ _ _

theorem radial_eq {n : ℝ} {f g : ℝ → ℂ} (h : (fun r => f r - g r) ∈ negligible n) :
    radialCoefficient n f = radialCoefficient n g := by
  rw [← sub_eq_zero, ← map_sub]
  exact radial_zero h

theorem power_nat (n : ℕ) (r : ℝ) : power n r = (r : ℂ)^n := by
  simp [power]

theorem peano {f : ℝ → ℂ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) :
    (fun r => f r - ∑ j ∈ Finset.range (n+1), jet j f * power j r) ∈ negligible n := by
  obtain ⟨U,hU,hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨b,hb,hsub⟩ := Metric.mem_nhds_iff.mp hU
  let V := Metric.ball (0 : ℝ) b
  have hm : V ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hb
  have ht := taylor_tendsto (convex_ball (0 : ℝ) b) (mem_ball_self hb) (hfU.mono hsub)
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[V] 0 := by
    rw [nhdsWithin_eq_nhds.mpr hm]
    exact nhdsWithin_le_nhds
  refine negligible_iff.mpr ((ht.mono_left hle).congr fun r => ?_)
  have hT : taylorWithinEval f n V 0 r = ∑ j ∈ Finset.range (n+1), jet j f * power j r := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [iteratedDerivWithin_of_isOpen isOpen_ball (mem_ball_self hb), jet, power_nat,
      sub_zero, Complex.real_smul]
    push_cast
    ring
  change ((r - 0) ^ n)⁻¹ • (f r - taylorWithinEval f n V 0 r) = _
  rw [hT, sub_zero, power_nat, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    div_eq_mul_inv, mul_comm]

/-- At radial degree n, a term with nonintegral q never contributes.
Integral q can only contribute the coefficient of degree n-q. -/
theorem radial_taylor_power {f : ℝ → ℂ} {n : ℕ} (hf : ContDiffAt ℝ n f 0)
    {q : ℝ} (hq : 0 ≤ q) :
    radialCoefficient n (fun r => power q r * f r) =
      ∑ j ∈ Finset.range (n+1), if q + (j : ℝ) = n then jet j f else 0 := by
  apply Eq.trans (b := radialCoefficient n
    (fun r => power q r * ∑ j ∈ Finset.range (n+1), jet j f * power j r))
  · apply radial_eq
    simp only [← mul_sub]
    exact negligible_product (peano hf) (power_limit hq)
  simp_rw [Finset.mul_sum]
  rw [radial_sum _ _ (fun j r => power q r * (jet j f * power j r))]
  apply Finset.sum_congr rfl
  intro j _
  have he : (fun r => power q r * (jet j f * power j r)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r => jet j f * power (q + j) r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [mul_left_comm, power_mul hr]
  rw [radial_congr he, radial_const_mul, radial_power]
  split <;> simp

theorem radial_taylor {f : ℝ → ℂ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) :
    radialCoefficient n f = jet n f := by
  simpa only [power, Real.rpow_zero, Complex.ofReal_one, one_mul, zero_add, Nat.cast_inj,
    Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ite_true] using
    radial_taylor_power hf (q := 0) le_rfl

end StressTensor.Separation
end
