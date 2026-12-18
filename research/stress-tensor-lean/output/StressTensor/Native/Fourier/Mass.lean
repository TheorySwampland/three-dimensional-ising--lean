module

public import StressTensor.Kernel.Witness
public import UniqueCFT.Field.Ordered.Cylinder

/-! A real pair of characteristic tests determines all the finite
measurements of a local field. The finite measures may be arbitrary
positive tilts, and no exponential moment hypothesis is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Fourier

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory UniqueCFT.Coupling UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)}

variable {ρ τ : Measure TemperedField} [IsFiniteMeasure ρ] [IsFiniteMeasure τ]

private theorem integrable_exp (ρ : Measure TemperedField) [IsFiniteMeasure ρ] (f : RealTest) :
    Integrable (fun ω : TemperedField => Complex.exp ((ω f : ℂ) * Complex.I)) ρ := by
  have he : Continuous (fun ω : TemperedField => Complex.exp ((ω f : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_eval_const f)).mul continuous_const)
  exact (integrable_const (1 : ℝ)).mono' he.measurable.aestronglyMeasurable
    (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

theorem local_map_eq
    (hc : ∀ f : Cylinder.Test V, (∫ ω, Real.cos (ω f.val) ∂ρ) = ∫ ω, Real.cos (ω f.val) ∂τ)
    (hs : ∀ f : Cylinder.Test V, (∫ ω, Real.sin (ω f.val) ∂ρ) = ∫ ω, Real.sin (ω f.val) ∂τ)
    {ι : Type} [Fintype ι] (f : ι → Cylinder.Test V) :
    ρ.map (Cylinder.read f) = τ.map (Cylinder.read f) := by
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨g,hg⟩ := UniqueCFT.OrderedTest.local_projection f L
  rw [charFunDual_apply, charFunDual_apply,
    integral_map (Cylinder.read_measurable f).aemeasurable (by fun_prop),
    integral_map (Cylinder.read_measurable f).aemeasurable (by fun_prop)]
  simp only [hg]
  apply Complex.ext
  · have h := (integral_re (integrable_exp ρ g.val)).symm
    have h' := (integral_re (integrable_exp τ g.val)).symm
    simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at h h'
    exact h.trans ((hc g).trans h'.symm)
  · have h := (integral_im (integrable_exp ρ g.val)).symm
    have h' := (integral_im (integrable_exp τ g.val)).symm
    simp only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] at h h'
    exact h.trans ((hs g).trans h'.symm)

end StressTensor.Native.Fourier
end
