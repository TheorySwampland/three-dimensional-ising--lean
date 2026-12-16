module

public import UniqueCFT.Entropy.Roll.LinearSlice
public import UniqueCFT.Entropy.Roll.LinearPay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common physical length coordinate for the lattice payment and
the remote error. No positive lower bound on the duration is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real MeasureTheory Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Roll.Guard

variable {R κ h s η y N M : ℝ} {W : Set ℂ} {S : Finset Site → ℝ}

theorem scale_live (N R κ s : ℝ) : live (N*R) κ (N*s) = N*live R κ s := by
  unfold live
  ring

theorem scale_time (hn : 0 < N) (ht : s ∈ Ioo 0 h) : N*s ∈ Ioo 0 (N*h) :=
  ⟨mul_pos hn ht.1,mul_lt_mul_of_pos_left ht.2 hn⟩

theorem scale_thin (hn : 0 < N) (hy : 4*h ≤ y*R) : 4*(N*h) ≤ y*(N*R) := by
  linarith only [mul_le_mul_of_nonneg_left hy hn.le]

namespace Run

variable (g : Run R κ h)
include g

theorem scale (hn : 0 < N) : Run (N*R) κ (N*h) :=
  ⟨mul_pos hn g.initial,g.slope,mul_nonneg hn.le g.duration,
    by linarith only [mul_le_mul_of_nonneg_left g.short hn.le]⟩

theorem price_scaled (hs : StripEntropy S M) (hn : 0 < N) (hη : 0 < η)
    (hw : Window W) (hd : Disjoint (swept (N*R) κ (N*h) \ closedBall 0 (N*R)) W) :
    IntervalIntegrable (fun t => N*price S (N*R) κ W η (N*t)) volume 0 h ∧
    (∫ t in (0:ℝ)..h, N*price S (N*R) κ W η (N*t)) ≤
      conditional (planeReading S) (ball 0 (N*R)) (swept (N*R) κ (N*h)) W := by
  have hdur := (g.scale hn).duration
  have he := (g.scale hn).pay hs hη hw hd
  have hi : IntervalIntegrable (price S (N*R) κ W η) volume 0 (N*h) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hdur,IntegrableOn,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact he.1
  have hj := hi.comp_mul_left (c := N)
  rw [zero_div,mul_div_cancel_left₀ _ hn.ne'] at hj
  refine ⟨hj.const_mul N,?_⟩
  rw [intervalIntegral.integral_const_mul,← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left,mul_zero,intervalIntegral.integral_of_le hdur,
    integral_Ioc_eq_integral_Ioo]
  exact he.2

theorem remote_integrable (hs : StripEntropy S M) (hn : 0 < N) (y η : ℝ) :
    IntervalIntegrable (fun t =>
      N^2*live R κ t*remoteLoss S y η (N*live R κ t)) volume 0 h := by
  have hl : Measurable (live R κ) := measurable_const.sub (measurable_const.mul measurable_id)
  have hm : Measurable (fun t => N^2*live R κ t*remoteLoss S y η (N*live R κ t)) :=
    (measurable_const.mul hl).mul ((remote_measurable S y η).comp (measurable_const.mul hl))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le g.duration]
  apply Integrable.of_bound hm.aestronglyMeasurable (N^2*R*(2*M))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ht
  have hp := (g.pos (Ioc_subset_Icc_self ht)).le
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg N) hp)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (g.radius_le (Ioc_subset_Icc_self ht)) (sq_nonneg N))
    (loss_bound hs.site _ _) (abs_nonneg _) (mul_pos (sq_pos_of_pos hn) g.initial).le

theorem control (hs : StripEntropy S M) (hn : 0 < N) (hη : 0 < η)
    (hw : Window W) (hd : Disjoint (swept (N*R) κ (N*h) \ closedBall 0 (N*R)) W)
    {G : ℝ → ℝ} (hf : IntervalIntegrable G volume 0 h)
    (he : ∀ t ∈ Ioo 0 h, G t ≤ N*price S (N*R) κ W η (N*t) +
      π*(N^2*live R κ t*remoteLoss S y η (N*live R κ t))) :
    (∫ t in (0:ℝ)..h, G t) ≤
      conditional (planeReading S) (ball 0 (N*R)) (swept (N*R) κ (N*h)) W +
      π*(∫ t in (0:ℝ)..h, N^2*live R κ t*remoteLoss S y η (N*live R κ t)) := by
  obtain ⟨hi,hp⟩ := g.price_scaled hs hn hη hw hd
  have hj := (g.remote_integrable hs hn y η).const_mul π
  have hk := intervalIntegral.integral_mono_on_of_le_Ioo g.duration hf (hi.add hj) he
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hk
  rw [intervalIntegral.integral_const_mul] at hp
  exact hk.trans (add_le_add hp le_rfl)

end Run
end UniqueCFT.Geometry.Roll.Linear
end
