module

public import UniqueCFT.Entropy.Loop.ForceRay
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The half-disk controls the finite truncation of the ray first
moment. Unlike the full moment, this bound requires no torque identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Step

open Set Real Filter MeasureTheory TwoSided Metric
open scoped Topology Interval

def halfDisk (x : ℝ) : Set ℂ := ball 0 x ∩ flat

theorem window_halfDisk (x : ℝ) : Window (halfDisk x) :=
  ⟨measurableSet_ball.inter measurable_flat, isBounded_ball.subset inter_subset_left⟩

/-- The lower half disk controls the pressure at a straight segment. -/
def HalfBound (S : Finset Site → ℝ) (K : ℝ) : Prop :=
  ∀ x, 0 < x → pressure S (halfDisk x) 0 ≤ K * (1 + log (2 + x)) / (1 + x) ^ 2

def fullRay (S : Finset Site → ℝ) (d x : ℝ) := pressure S (region d) (-(x : ℂ))

def truncation (S : Finset Site → ℝ) (d L : ℝ) :=
  ∫ x in (0 : ℝ)..L, x * fullRay S d x

variable {S : Finset Site → ℝ} {M K d L x : ℝ}

theorem half_subset (x d : ℝ) (a : Circle) :
    condition (halfDisk x) 0 a ⊆ condition (region d) (-(x : ℂ)) a := by
  intro i hi
  have h₁ := mem_ball.mp hi.1
  have h₂ : (0 + rotation a (embed i)).im < 0 := hi.2
  rw [dist_zero_right, zero_add] at h₁
  apply Or.inr
  refine ⟨?_, by simpa using h₂⟩
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  linarith only [(Complex.re_le_norm _).trans_lt h₁]

theorem fullRay_le (hs : Submodular S) (hb : SiteBound S M) (d x : ℝ) :
    fullRay S d x ≤ pressure S (halfDisk x) 0 :=
  integral_mono (integrable_score hb (measurable_region d) (-(x : ℂ)))
    (integrable_score hb (window_halfDisk x).measurable 0)
    (fun a => score_antitone hs hb (half_subset x d a))

theorem fullRay_measurable (S : Finset Site → ℝ) (d : ℝ) : Measurable (fullRay S d) :=
  measurable_pressure S (K := fun _ : ℝ => region d)
    (measurable_snd (measurable_region d)) Complex.measurable_ofReal.neg

theorem truncation_integrable (hb : SiteBound S M) (d : ℝ) (hL : 0 ≤ L) :
    IntervalIntegrable (fun x => x * fullRay S d x) volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
  have hm : Measurable (fun x => x * fullRay S d x) :=
    measurable_id'.mul (fullRay_measurable S d)
  apply Integrable.of_bound hm.aestronglyMeasurable (L * M)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx.1]
  exact mul_le_mul hx.2 (pressure_bound hb _ _) (abs_nonneg _) hL

theorem HalfBound.weighted (h : HalfBound S K) (hs : Submodular S) (hb : SiteBound S M)
    (hk : 0 ≤ K) (d : ℝ) (hx : x ∈ Ioc 0 L) :
    x * fullRay S d x ≤ K * (1 + log (2 + L)) * (1 + x)⁻¹ := by
  have hx' : 0 < x := hx.1
  have hp : 0 < 1 + x := by linarith
  have hu := (fullRay_le hs hb d x).trans (h x hx')
  have hl := mul_le_mul_of_nonneg_left (add_le_add_right
    (log_le_log (by linarith : 0 < 2 + x) (add_le_add_right hx.2 2)) 1) hk
  have hn : 0 ≤ K * (1 + log (2 + x)) :=
    mul_nonneg hk (add_nonneg zero_le_one (log_nonneg (by linarith)))
  calc
    x * fullRay S d x ≤ x * (K * (1 + log (2 + x)) / (1 + x) ^ 2) :=
      mul_le_mul_of_nonneg_left hu hx'.le
    _ ≤ (1 + x) * (K * (1 + log (2 + x)) / (1 + x) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (div_nonneg hn (sq_nonneg _))
    _ = K * (1 + log (2 + x)) * (1 + x)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (inv_nonneg.mpr hp.le)

theorem HalfBound.truncation_le (h : HalfBound S K) (hs : Submodular S) (hb : SiteBound S M)
    (hk : 0 ≤ K) (d : ℝ) (hL : 0 ≤ L) :
    truncation S d L ≤ K * (1 + log (2 + L)) ^ 2 := by
  have hi : IntervalIntegrable (fun x : ℝ => (1 + x)⁻¹) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL]
    exact (continuousOn_const.add continuousOn_id).inv₀ fun x hx =>
      (show 0 < 1 + x by linarith [hx.1]).ne'
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hL (truncation_integrable hb d hL)
    (hi.const_mul (K * (1 + log (2 + L))))
    (fun _ hx => h.weighted hs hb hk d (Ioo_subset_Ioc_self hx))
  have hz : (0 : ℝ) ∉ [[1 + 0, 1 + L]] := by rw [uIcc_of_le (by linarith)]; norm_num
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left
    (fun x : ℝ => x⁻¹), integral_inv hz, add_zero, div_one] at he
  apply he.trans
  rw [sq, ← mul_assoc]
  have hp := log_nonneg (by linarith : 1 ≤ 2 + L)
  have hv := log_le_log (by linarith : 0 < 1 + L) (by linarith : 1 + L ≤ 2 + L)
  exact mul_le_mul_of_nonneg_left (by linarith only [hv]) (mul_nonneg hk (by linarith))

end UniqueCFT.Entropy.Sweep.Step
end
