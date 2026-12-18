module

public import StressTensor.Charge.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The cutoff uses the Euclidean squared radius. Its support is
controlled in the ambient coordinate supremum norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge.Window

open MeasureTheory QFTInfra.Foundation Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {f : Point 2 → ℝ} {χ : ℝ → ℝ} {t : ℝ}

theorem cutoff_exists : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ r : ℝ, |r| ≤ 1 → χ r = 1) ∧ (∀ r : ℝ, 4 ≤ |r| → χ r = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, fun r hr => b.one_of_mem_closedBall ?_,
    fun r hr => b.zero_of_le_dist ?_⟩
  · simpa [Metric.mem_closedBall, b] using hr
  · simpa [b] using hr

theorem probe_exists : ∃ f : Point 2 → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∫ x, f x) = 1 ∧ ∀ x, f x ≠ 0 → ‖x‖ ≤ 1 := by
  let b : ContDiffBump (0 : Point 2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed,
    b.integral_normed, fun x hx => ?_⟩
  have h : x ∈ Function.support (b.normed volume) := hx
  rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
  exact h.le

theorem rescale_exists (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : 0 < t) (z : Point 2) :
    ∃ a : RealTest, ∀ x, a (z + t ^ 2 • x) = f x := by
  let g (y : Point 2) := f ((t ^ 2)⁻¹ • (y - z))
  have hne : (t ^ 2)⁻¹ ≠ 0 := by positivity
  have hgc : HasCompactSupport g :=
    (hc.comp_smul hne).comp_homeomorph (Homeomorph.subRight z)
  have hgs : ContDiff ℝ ∞ g :=
    hs.comp (by fun_prop)
  refine ⟨hgc.toSchwartzMap hgs, fun x => ?_⟩
  change g _ = _
  simp [g, inv_smul_smul₀ (pow_ne_zero 2 ht.ne')]

theorem radius_square (u : Point 2) : radius u ^ 2 = ∑ i, u i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem radius_square_smooth : ContDiff ℝ ∞ (fun u : Point 2 => radius u ^ 2) := by
  simp only [radius_square]
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ _ i).pow 2

theorem coord_square (x : Point 2) (i : Fin 3) : x i ^ 2 ≤ radius x ^ 2 := by
  rw [radius_square]
  exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

def cutoff (χ : ℝ → ℝ) (t : ℝ) (u : Point 2) : ℝ := χ (radius (t⁻¹ • u) ^ 2)

theorem cutoff_smooth (hs : ContDiff ℝ ∞ χ) (t : ℝ) : ContDiff ℝ ∞ (cutoff χ t) :=
  hs.comp (radius_square_smooth.comp (by fun_prop))

theorem cutoff_compact (ho : ∀ r : ℝ, 4 ≤ |r| → χ r = 0) (ht : 0 < t) :
    HasCompactSupport (cutoff χ t) := by
  have h : HasCompactSupport (fun u : Point 2 => χ (radius u ^ 2)) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Point 2) 2)
    intro x hx
    have hr : radius x ^ 2 < 4 :=
      lt_of_not_ge fun hr => hx (ho _ (hr.trans (le_abs_self _)))
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    intro i
    have hi := (coord_square x i).trans_lt hr
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  exact h.comp_smul (inv_ne_zero ht.ne')

theorem near_inner (ht : 0 < t) (ht' : t < 1 / 4) (x : Point 2) (hx : ‖x‖ ≤ 1) :
    radius (t⁻¹ • (t ^ 2 • x)) ^ 2 < 1 := by
  rw [smul_smul, show t⁻¹ * t ^ 2 = t by field_simp, radius_square]
  have h (i : Fin 3) : (t • x) i ^ 2 ≤ t ^ 2 := by
    have hi : |x i| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans hx
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hi 2)
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  nlinarith [h 0, h (Fin.succ 0), h (Fin.succ (Fin.succ 0))]

theorem far_outer (ht : 0 < t) (ht' : t < 1 / 4) (x : Point 2) (hx : ‖x‖ ≤ 1) :
    4 < radius (t⁻¹ • (e + t ^ 2 • x)) ^ 2 := by
  refine lt_of_lt_of_le ?_ (coord_square _ 0)
  have hi : -1 ≤ x 0 := by
    have ha : |x 0| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x 0).trans hx
    exact (abs_le.mp ha).1
  have h0 : 2 < t⁻¹ * (1 + t ^ 2 * x 0) := by
    rw [lt_inv_mul_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg t)]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, e, Matrix.cons_val_zero]
  nlinarith

theorem near_cutoff (hi : ∀ r : ℝ, |r| ≤ 1 → χ r = 1) (ht : 0 < t) (ht' : t < 1 / 4)
    (x : Point 2) (hx : ‖x‖ ≤ 1) :
    cutoff χ t =ᶠ[𝓝 (t ^ 2 • x)] fun _ => 1 := by
  have h : Continuous (fun z : Point 2 => radius (t⁻¹ • z) ^ 2) :=
    radius_square_smooth.continuous.comp (by fun_prop)
  filter_upwards [h.continuousAt.eventually_lt_const (near_inner ht ht' x hx)] with y hy
  exact hi _ (by rw [abs_of_nonneg (sq_nonneg _)]; exact hy.le)

theorem far_cutoff (ho : ∀ r : ℝ, 4 ≤ |r| → χ r = 0) (ht : 0 < t) (ht' : t < 1 / 4)
    (x : Point 2) (hx : ‖x‖ ≤ 1) :
    cutoff χ t =ᶠ[𝓝 (e + t ^ 2 • x)] fun _ => 0 := by
  have h : Continuous (fun z : Point 2 => radius (t⁻¹ • z) ^ 2) :=
    radius_square_smooth.continuous.comp (by fun_prop)
  filter_upwards [h.continuousAt.eventually_const_lt (far_outer ht ht' x hx)] with y hy
  exact ho _ (hy.le.trans (le_abs_self _))

end StressTensor.Charge.Window
end
