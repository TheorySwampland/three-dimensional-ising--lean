module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Layer-cake averaging on a finite height window. Integrating the
positive tail over proper lengths gives the logarithm which isolates
the inverse-length coefficient. No continuity of the tail is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {c T q : ℝ}

/-- The length of the part of (c,T] lying below x. -/
def tailLength (c T x : ℝ) : ℝ := max (min T x - c) 0

theorem integrable_tailLength (hf : Measurable f) (hc : 0 ≤ c) (hT : 0 ≤ T) :
    Integrable (fun ω => tailLength c T (f ω)) μ := by
  refine (integrable_const T).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · unfold tailLength
    exact ((measurable_const.min hf).sub measurable_const |>.max measurable_const).aestronglyMeasurable
  · unfold tailLength
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _ : 0 ≤ tailLength c T (f ω))]
    exact max_le (sub_le_self _ hc |>.trans (min_le_left _ _)) hT

/-- A possible atom at any threshold is harmless. -/
theorem integral_tailLength (hf : Measurable f) (c T : ℝ) :
    (∫ ω, tailLength c T (f ω) ∂μ) =
      ∫ s in Ioc c T, μ.real {ω | s ≤ f ω} := by
  let H := fun (s : ℝ) (ω : Ω) => {ω | s ≤ f ω}.indicator (fun _ => (1 : ℝ)) ω
  have hH : Integrable (Function.uncurry H) ((volume.restrict (Ioc c T)).prod μ) := by
    have hu : MeasurableSet {p : ℝ × Ω | p.1 ≤ f p.2} :=
      measurableSet_le measurable_fst (hf.comp measurable_snd)
    exact (integrable_const (1 : ℝ)).indicator hu
  have hv (ω : Ω) : (∫ s in Ioc c T, H s ω) = tailLength c T (f ω) := by
    have he : (fun s => H s ω) = (Iic (f ω)).indicator (fun _ => (1 : ℝ)) := by
      funext s
      simp only [H, indicator, mem_ofPred_eq, mem_Iic]
    rw [he, integral_indicator_const _ measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic,
      inter_comm, Ioc_inter_Iic, Real.volume_real_Ioc, smul_eq_mul, mul_one]
    rfl
  have hu (s : ℝ) : (∫ ω, H s ω ∂μ) = μ.real {ω | s ≤ f ω} :=
    integral_indicator_one (measurableSet_le measurable_const hf)
  simpa only [hu, hv] using (integral_integral_swap hH).symm

/-- A tail q/s contributes exactly q log(T/c) between the two cutoffs. -/
theorem integral_tailLength_of_homogeneous (hf : Measurable f) (hc : 0 < c) (ht : c ≤ T)
    (h : ∀ s : ℝ, c < s → μ.real {ω | s ≤ f ω} = q / s) :
    (∫ ω, tailLength c T (f ω) ∂μ) = q * Real.log (T / c) := by
  rw [integral_tailLength hf]
  calc
    _ = ∫ s in Ioc c T, q * s⁻¹ := by
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs => (h s hs.1).trans (div_eq_mul_inv _ _)
    _ = q * Real.log (T / c) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le ht,
        integral_inv_of_pos hc (hc.trans_le ht)]

end UniqueCFT.Diamond
end
