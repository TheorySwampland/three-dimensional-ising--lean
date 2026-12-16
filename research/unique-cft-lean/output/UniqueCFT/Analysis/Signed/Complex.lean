module

public import UniqueCFT.Analysis.Signed.Definition
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Norm

/-! Complex local readings and the real and imaginary parts of their
bilinear pairings. The real estimates also secure integrability of
every mixed product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open Filter MeasureTheory

variable {Ω : Type*} {m n : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]

structure ComplexReading (P : Measure Ω) (m : MeasurableSpace Ω) (F : Ω → ℂ) : Prop where
  measurable : AEStronglyMeasurable[m] F P
  integrable : Integrable F P

def complexSize (P : Measure Ω) (F : Ω → ℂ) := ∫ x, ‖F x‖ ∂P

variable {P : Measure Ω} {F H : Ω → ℂ} {G : Ω → ℝ} {C D : ℝ}

theorem Reading.complex (hg : Reading P m G) : ComplexReading P m (fun x => (G x : ℂ)) :=
  ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hg.measurable, hg.integrable.ofReal⟩

namespace ComplexReading

theorem re (hf : ComplexReading P m F) : Reading P m (fun x => (F x).re) :=
  ⟨Complex.continuous_re.comp_aestronglyMeasurable hf.measurable, hf.integrable.re⟩

theorem im (hf : ComplexReading P m F) : Reading P m (fun x => (F x).im) :=
  ⟨Complex.continuous_im.comp_aestronglyMeasurable hf.measurable, hf.integrable.im⟩

theorem norm (hf : ComplexReading P m F) : Reading P m (fun x => ‖F x‖) :=
  ⟨continuous_norm.comp_aestronglyMeasurable hf.measurable, hf.integrable.norm⟩

theorem re_size (hf : ComplexReading P m F) : size P (fun x => (F x).re) ≤ complexSize P F :=
  integral_mono hf.re.integrable.abs hf.integrable.norm (fun _ => Complex.abs_re_le_norm _)

theorem im_size (hf : ComplexReading P m F) : size P (fun x => (F x).im) ≤ complexSize P F :=
  integral_mono hf.im.integrable.abs hf.integrable.norm (fun _ => Complex.abs_im_le_norm _)

theorem re_zero (hf : ComplexReading P m F) (hF : (∫ x, F x ∂P) = 0) :
    (∫ x, (F x).re ∂P) = 0 :=
  (integral_re hf.integrable).trans (by rw [hF, map_zero])

theorem im_zero (hf : ComplexReading P m F) (hF : (∫ x, F x ∂P) = 0) :
    (∫ x, (F x).im ∂P) = 0 :=
  (integral_im hf.integrable).trans (by rw [hF, map_zero])

end ComplexReading

theorem complexSize_nonneg (P : Measure Ω) (F : Ω → ℂ) : 0 ≤ complexSize P F :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem Estimate.integrable_complex (h : Estimate P m n C D)
    (hf : ComplexReading P m F) (hh : ComplexReading P n H) :
    Integrable (fun x => F x * H x) P := by
  refine (h.pair hf.norm hh.norm).1.mono'
    (hf.integrable.aestronglyMeasurable.mul hh.integrable.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun _ => (norm_mul _ _).le

theorem Estimate.complex_parts (h : Estimate P m n C D)
    (hf : ComplexReading P m F) (hh : ComplexReading P n H) :
    (∫ x, F x * H x ∂P).re =
        (∫ x, (F x).re * (H x).re ∂P) - (∫ x, (F x).im * (H x).im ∂P) ∧
    (∫ x, F x * H x ∂P).im =
        (∫ x, (F x).re * (H x).im ∂P) + (∫ x, (F x).im * (H x).re ∂P) := by
  constructor
  · refine (integral_re (h.integrable_complex hf hh)).symm.trans ?_
    change (∫ x, (F x * H x).re ∂P) = _
    simp_rw [Complex.mul_re]
    exact integral_sub (h.pair hf.re hh.re).1 (h.pair hf.im hh.im).1
  · refine (integral_im (h.integrable_complex hf hh)).symm.trans ?_
    change (∫ x, (F x * H x).im ∂P) = _
    simp_rw [Complex.mul_im]
    exact integral_add (h.pair hf.re hh.im).1 (h.pair hf.im hh.re).1

end UniqueCFT.Signed

end
