module

public import StressTensor.RadialAnalytic.Bound
public import UniqueCFT.Conformal.Radial.Regularity
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Operator-norm analyticity on the positive time axis for arbitrary
symmetric contraction semigroups, applied to the radial semigroup. -/

@[expose] public section
noncomputable section
namespace StressTensor.RadialAnalytic

open Set Filter UniqueCFT
open scoped Topology NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ → H →L[ℝ] H} (d : SymmetricSemigroup.Laws T) {t a y : ℝ}

private def series (T : ℝ → H →L[ℝ] H) (t : ℝ) :
    FormalMultilinearSeries ℝ ℝ (H →L[ℝ] H) :=
  fun n => (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n T t

include d

private theorem radius_le (ha : 0 < a) (ht : a < t) {r : ℝ≥0}
    (hr : Real.exp 1 * (2/a) * r ≤ 1) : (r : ℝ≥0∞) ≤ (series T t).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro n
  change ‖(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n T t‖ * _ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_inv,Nat.abs_cast]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * (Real.exp 1 * (2/a))^n) * r^n := by
      gcongr
      exact factorial_bound d n ha ht
    _ = (Real.exp 1 * (2/a) * r)^n := by
      rw [inv_mul_cancel_left₀ (by positivity),← mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) hr

private theorem estimate (ha : 0 < a) (ht : 3*a < t) (hy : ‖y‖ < a) (n : ℕ) :
    ‖T (t+y) - ∑ k ∈ Finset.range (n+1), series T t k (fun _ => y)‖ ≤
      ((a/2)⁻¹ * ‖y‖) * (Real.exp 1 * (2/a) * ‖y‖)^n := by
  have hs (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : 2*a < t + s • y := by
    rw [Real.norm_eq_abs] at hy
    rw [smul_eq_mul]
    nlinarith only [ht, (abs_lt.mp hy).1, h.1, h.2, ha]
  have hT (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ((n:WithTop ℕ∞)+1) T (t+s • y) := by
    have ht' : 0 < t+s • y := lt_trans (by positivity) (hs s h)
    simpa only [Nat.cast_succ] using ((d.contDiffOn (n+1)).contDiffAt (Ioi_mem_nhds ht'))
  have H := map_add_eq_sum_add_integral_iteratedFDeriv (n := n) hT
  let B := (a/2)⁻¹ * ((n.factorial : ℝ) * (Real.exp 1 * (2/a))^n)
  have hI : ‖∫ s : ℝ in (0:ℝ)..1, (1-s)^n •
      iteratedFDeriv ℝ (n+1) T (t + s • y) (fun _ => y)‖ ≤ B * ‖y‖^(n+1) := by
    suffices h : _ ≤ B * ‖y‖^(n+1) * |(1:ℝ)-0| by simpa using h
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s h
    rw [uIoc_of_le zero_le_one] at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h.2) n),
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, norm_smul, norm_pow]
    have hb := remainder_bound d n ha (hs s ⟨h.1.le,h.2⟩)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hb
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀
      (sub_nonneg.mpr h.2) (sub_le_self _ h.1.le))).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  simp only [series,smul_apply]
  rw [H,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_inv,Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
  unfold B
  rw [mul_pow (Real.exp 1 * (2/a)) ‖y‖,pow_succ]
  field_simp

theorem semigroup_analytic (ht : 0 < t) : AnalyticAt ℝ T t := by
  let a := t/4
  have ha : 0 < a := by unfold a; positivity
  have ht' : 3*a < t := by unfold a; linarith
  let c := Real.exp 1 * (2/a)
  have hc : 0 < c := by unfold c; positivity
  let r : ℝ≥0 := ⟨min a c⁻¹, by positivity⟩
  have hr : 0 < r := show (0:ℝ) < min a c⁻¹ by positivity
  have hr' : c * r ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_right a c⁻¹) hc.le).trans_eq
    (mul_inv_cancel₀ hc.ne')
  have hrp := radius_le d ha (show a < t by linarith) (r := r) hr'
  refine ⟨series T t, r, hrp, ENNReal.coe_pos.mpr hr, ?_⟩
  intro y hy
  have hy' : ‖y‖ < (r:ℝ) := ENNReal.coe_lt_coe.mp (mem_eball_zero_iff.mp hy)
  have hya := hy'.trans_le (min_le_left a c⁻¹)
  have hyc : c * ‖y‖ < 1 := (mul_lt_mul_of_pos_left hy' hc).trans_le hr'
  have hp := (series T t).hasSum (Metric.eball_subset_eball hrp hy)
  suffices he : T (t+y) = (series T t).sum y by rw [he]; exact hp
  have h₁ := (tendsto_const_nhds (x := T (t+y)) |>.sub
    (hp.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).norm
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hyc).const_mul
    ((a/2)⁻¹ * ‖y‖)
  rw [mul_zero] at h₂
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto' h₁ h₂ (estimate d ha ht' hya)))

omit d

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory UniqueCFT.Radial

theorem S_analytic {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (ht : 0 < t) : AnalyticAt ℝ (S hcf.1) t :=
  semigroup_analytic (S_laws hμ hcf) ht

end StressTensor.RadialAnalytic
end
