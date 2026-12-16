module

public import UniqueCFT.Observation.MaskGaussian
public import UniqueCFT.Observation.FiniteDifference.Report

/-! The coupled observation obtained by switching between signal plus
noise and an independent noise has the finite mixture density with
precisely the projected signal. The likelihood evaluated on this input
may still refer to a different model. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.StableMask

open MeasureTheory ProbabilityTheory

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    {V : Submodule ℝ (Lp ℝ 2 μ)} (h : StableMask V S)

/-- The partially visible deterministic signal. -/
def signal (A : I → V) (i : I) : V := h.select (A i) 0

theorem signal_coe (A : I → V) (i : I) :
    (h.signal A i).val = maskProjection μ h.measurable (A i).val := by
  rw [signal, select_coe, switchInput_projection h.measurable]
  simp

/-- An observation with the second noise sample on the invisible region. -/
def report (A : I → V) (x : I × V × V) : V := h.select (A x.1 + x.2.1) x.2.2

theorem report_eq (A : I → V) (x : I × V × V) :
    h.report A x = h.signal A x.1 + h.select x.2.1 x.2.2 := by
  rw [report, add_comm, h.select_signal, add_comm]
  rfl

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- The input law of every partially revealed mask is explicit. -/
theorem measurePreserving_report (p : I → ℝ) (A : I → V) (hp : ∀ i, 0 ≤ p i) :
    MeasurePreserving (h.report A)
      ((finiteLaw p).prod ((stdGaussian V).prod (stdGaussian V)))
      (densityMeasure (stdGaussian V) (Mixture.density p (h.signal A))) := by
  have he : h.report A = fun x : I × V × V => h.signal A x.1 + h.select x.2.1 x.2.2 :=
    funext (h.report_eq A)
  rw [he]
  exact (Mixture.measurePreserving_report p (h.signal A) hp).comp
    ((MeasurePreserving.id _).prod h.measurePreserving_select)

/-- Pull the masked report back to arbitrary spin and noise spaces.
The map producing the pair of noises may itself be a projection of a
common higher-dimensional Gaussian array. -/
theorem measurePreserving_report_of_noise {U W : Type*} [MeasurableSpace U] [MeasurableSpace W]
    {ρ : Measure U} {ν : Measure W} [SFinite ρ] [SFinite ν]
    {p : I → ℝ} (A : I → V) (hp : ∀ i, 0 ≤ p i)
    {σ : U → I} {Z : W → V × V} (hσ : MeasurePreserving σ ρ (finiteLaw p))
    (hZ : MeasurePreserving Z ν ((stdGaussian V).prod (stdGaussian V))) :
    MeasurePreserving (fun x : U × W => h.select (A (σ x.1) + (Z x.2).1) (Z x.2).2)
      (ρ.prod ν) (densityMeasure (stdGaussian V) (Mixture.density p (h.signal A))) :=
  (h.measurePreserving_report p A hp).comp (hσ.prod hZ)

end UniqueCFT.Observation.StableMask
end
