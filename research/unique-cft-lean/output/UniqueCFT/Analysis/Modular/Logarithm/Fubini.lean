module

public import UniqueCFT.Analysis.Modular.Logarithm.Spectral
public import UniqueCFT.Analysis.Modular.Logarithm.Scalar
import Mathlib.MeasureTheory.Integral.Prod

/-! Passing from the resolvent integral to a spectral logarithm. Absolute
integrability of the averaged gap implies joint absolute integrability,
because opposite signs can cancel only by an integrable amount. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open MeasureTheory Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E) (x : E)

theorem resValue_integral {t : ℝ} (ht : 0 < t) :
    resValue S x t = ∫ s, s.val / (1 - s.val + t * s.val) ∂spectral S x :=
  re_inner_real_cfc S x
    (continuousOn_id.div (by fun_prop) (fun _ hs => (denominator_pos ht hs).ne'))

theorem gap_integral {t : ℝ} (ht : 0 < t) :
    gap S x t = ∫ s, scalarGap t s.val ∂spectral S x := by
  have h : ContinuousOn (fun s => s / (1 - s + t * s)) Axis :=
    continuousOn_id.div (by fun_prop) (fun _ hs => (denominator_pos ht hs).ne')
  rw [gap, resValue_integral S x ht]
  simp only [scalarGap]
  rw [integral_sub (spectral_integrable S x h) (integrable_const _),
    integral_const, smul_eq_mul, spectral_mass, mul_one_div]

theorem integral_norm_scalarGap_le {t : ℝ} (ht : 0 < t) :
    (∫ s, ‖scalarGap t s.val‖ ∂spectral S x) ≤
      ‖gap S x t‖ + ‖x‖ ^ 2 * (4 / (1 + t) ^ 2) := by
  have hi := spectral_integrable S x (continuousOn_scalarGap ht)
  have hh := hi.const_mul (sign t)
  calc
    _ ≤ ∫ s, sign t * scalarGap t s.val + 4 / (1 + t) ^ 2 ∂spectral S x := by
      apply integral_mono hi.norm (hh.add (integrable_const _))
      exact fun s => scalarGap_bound ht (spectrum_transform S s.property)
    _ = sign t * gap S x t + ‖x‖ ^ 2 * (4 / (1 + t) ^ 2) := by
      rw [integral_add hh (integrable_const _), integral_const_mul, ← gap_integral S x ht,
        integral_const, smul_eq_mul, spectral_mass]
    _ ≤ _ := by
      refine add_le_add_left ?_ _
      exact (le_abs_self _).trans_eq (by rw [← Real.norm_eq_abs, norm_mul, norm_sign, one_mul])

theorem integrable_scalarGap (hi : IntegrableOn (gap S x) (Ioi 0)) :
    Integrable (fun z => scalarGap z.1 z.2.val)
      ((volume.restrict (Ioi (0 : ℝ))).prod (spectral S x)) := by
  have hm : AEStronglyMeasurable (fun z => scalarGap z.1 z.2.val)
      ((volume.restrict (Ioi (0 : ℝ))).prod (spectral S x)) := by
    unfold scalarGap
    fun_prop
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact spectral_integrable S x (continuousOn_scalarGap ht)
  · refine (hi.norm.add (integrable_error.const_mul (‖x‖ ^ 2))).mono_nonneg
      hm.norm.integral_prod_right'
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integral_norm_scalarGap_le S x ht

/-- The sole integrability requirement is the one on the resolvent
expression appearing in the definition of entropy. -/
theorem entropy_integral (hi : IntegrableOn (gap S x) (Ioi 0)) :
    Integrable (fun s => -logRatio s.val) (spectral S x) ∧
      entropy S x = ∫ s, -logRatio s.val ∂spectral S x := by
  have hf := integrable_scalarGap S x hi
  have he : (fun s => ∫ t in Ioi (0 : ℝ), scalarGap t s.val) =ᵐ[spectral S x]
      (fun s => -logRatio s.val) := by
    filter_upwards [hf.prod_left_ae, spectral_interior S x] with s hs ho
    exact scalarGap_integral ho.1 ho.2 hs
  refine ⟨hf.integral_prod_right.congr he, ?_⟩
  rw [← integral_congr_ae he, ← integral_prod_symm _ hf, integral_prod _ hf, entropy]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact gap_integral S x ht

end UniqueCFT.Modular.Logarithm
end
