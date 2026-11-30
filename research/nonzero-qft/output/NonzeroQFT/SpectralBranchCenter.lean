module

public import NonzeroQFT.SpectralBranchLaplace
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The compact time portion of the Fourier integral is entire. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace NonzeroQFT

/-- The Fourier integral over the compact time interval. -/
def spectralBranchCenter (A : ℝ) (h : ℝ → ℂ) (q : ℂ) : ℂ :=
  ∫ t in Icc (-A) A, spectralBranchPhase q t * h t

private theorem norm_spectralBranchPhase_le {A : ℝ} {t : ℝ} (ht : |t| ≤ A) (q : ℂ) :
    ‖spectralBranchPhase q t‖ ≤ Real.exp (A * |q.im|) := by
  rw [norm_spectralBranchPhase, Real.exp_le_exp]
  calc
    q.im * t ≤ |q.im * t| := le_abs_self _
    _ = |t| * |q.im| := by rw [abs_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (abs_nonneg _)

private theorem abs_le_of_mem_timeInterval {A t : ℝ} (ht : t ∈ Icc (-A) A) : |t| ≤ A :=
  abs_le.2 ht

theorem norm_spectralBranchCenter_le {A K : ℝ} (hA : 0 ≤ A)
    {h : ℝ → ℂ} (hh : ∀ t ∈ Icc (-A) A, ‖h t‖ ≤ K) (q : ℂ) :
    ‖spectralBranchCenter A h q‖ ≤ (2 * A * K) * Real.exp (A * |q.im|) := by
  calc
    _ ≤ (Real.exp (A * |q.im|) * K) * volume.real (Icc (-A) A) := by
      apply norm_setIntegral_le_of_norm_le_const_ae (measure_Icc_lt_top)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      rw [norm_mul]
      exact mul_le_mul (norm_spectralBranchPhase_le (abs_le_of_mem_timeInterval ht) q)
        (hh t ht) (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring

/-- Compact time integration preserves holomorphy on all of the Fourier plane. -/
theorem differentiable_spectralBranchCenter {A : ℝ} (hA : 0 ≤ A) {h : ℝ → ℂ}
    (hh : IntegrableOn h (Icc (-A) A)) : Differentiable ℂ (spectralBranchCenter A h) := by
  intro q
  let ν := (volume : Measure ℝ).restrict (Icc (-A) A)
  let D (w : ℂ) (t : ℝ) := ((-Complex.I) * t) * spectralBranchPhase w t * h t
  have hmeas (w : ℂ) :
      AEStronglyMeasurable (fun t => spectralBranchPhase w t * h t) ν :=
    (show Continuous (spectralBranchPhase w) by unfold spectralBranchPhase; fun_prop).aestronglyMeasurable.mul hh.1
  have hmeasD (w : ℂ) : AEStronglyMeasurable (D w) ν :=
    (show Continuous (fun t : ℝ => ((-Complex.I) * t) * spectralBranchPhase w t) by
      unfold spectralBranchPhase
      fun_prop).aestronglyMeasurable.mul hh.1
  have hbound (t : ℝ) (ht : t ∈ Icc (-A) A) (w : ℂ) :
      ‖spectralBranchPhase w t‖ ≤ Real.exp (A * |w.im|) :=
    norm_spectralBranchPhase_le (abs_le_of_mem_timeInterval ht) w
  have hlocal (w : ℂ) (hw : w ∈ ball q 1) : |w.im| ≤ |q.im| + 1 := by
    calc
      |w.im| ≤ |w.im - q.im| + |q.im| := by
        simpa only [sub_add_cancel] using abs_add_le (w.im - q.im) q.im
      _ ≤ ‖w - q‖ + |q.im| := by
        rw [← Complex.sub_im]
        exact add_le_add_left (Complex.abs_im_le_norm _) _
      _ ≤ |q.im| + 1 := by
        have hw' : ‖w - q‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
        linarith
  apply HasDerivAt.differentiableAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun w t => spectralBranchPhase w t * h t) (F' := D)
    (bound := fun t => (A * Real.exp (A * (|q.im| + 1))) * ‖h t‖)
    (ball_mem_nhds q zero_lt_one) (Eventually.of_forall hmeas)
    ?_ (hmeasD q) ?_ (hh.norm.const_mul _) ?_).2
  · apply (hh.norm.const_mul (Real.exp (A * |q.im|))).mono' (hmeas q)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound t ht q) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht w hw
    have hphase := (hbound t ht w).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hlocal w hw) hA))
    simp only [D, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      one_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (abs_le_of_mem_timeInterval ht) hphase (norm_nonneg _) hA) (norm_nonneg _)
  · exact ae_of_all _ fun t w _ => by
      have harg : HasDerivAt (fun z : ℂ => -Complex.I * z * t) (-Complex.I * t) w := by
        simpa using (((hasDerivAt_id w).const_mul (-Complex.I)).mul_const (t : ℂ))
      simpa only [D, spectralBranchPhase, mul_comm (Complex.exp _)] using
        harg.cexp.mul_const (h t)

/-- Exponential slice decay implies integrability of the ordinary Fourier integrand. -/
theorem integrable_spectralBranchPhase_of_decay {m K : ℝ} (hm : 0 < m)
    {h : ℝ → ℂ} (hh : AEStronglyMeasurable h volume)
    (hdecay : ∀ t, ‖h t‖ ≤ K * Real.exp (-m * |t|)) (q : ℝ) :
    Integrable (fun t => spectralBranchPhase q t * h t) volume := by
  have hmajor : Integrable (fun t : ℝ => Real.exp (-m * |t|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_exp_mul_Iic hm 0).congr_fun (fun t ht => ?_) measurableSet_Iic
      rw [abs_of_nonpos (mem_Iic.mp ht), neg_mul_neg]
    · refine (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hm) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
      rw [abs_of_pos (mem_Ioi.mp ht)]
  apply (hmajor.const_mul K).mono'
    ((show Continuous (spectralBranchPhase (q : ℂ)) by
      unfold spectralBranchPhase
      fun_prop).aestronglyMeasurable.mul hh)
  exact ae_of_all _ fun t => by simpa [norm_mul, norm_spectralBranchPhase] using hdecay t

end NonzeroQFT
