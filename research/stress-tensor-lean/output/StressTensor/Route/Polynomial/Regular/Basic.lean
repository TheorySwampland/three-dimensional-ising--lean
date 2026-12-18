module

public import StressTensor.Orbit.Seed
public import StressTensor.Route.Polynomial.Readout
import UniqueCFT.Field.Coupling.Shift

/-! A pair of translated smooth windows on a common reflected grid. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open StressTensor.Separation
open MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def regular (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (P : Grid a)
    (r : Seed) (t : ℝ) (ht : 0 < t) (g h : Fin 4) (R : ℝ) (f : Point 2 → ℝ)
    (σ : SpinConfiguration) : ℝ :=
  ∫ x, f x * (readout ν p (reflectedGrid P g) (R+t) (bump r t ht (act g x)) σ *
    readout ν p (reflectedGrid P h) (R+t) (bump r t ht (act h x)) σ) ∂localVolume R

variable (r : Seed) (t : ℝ) (ht : 0 < t)

theorem bump_shift (x : Point 2) :
    bump r t ht x = (bump r t ht 0).compSubConstCLM ℝ x := by
  ext y
  change _ = bump r t ht 0 (y - x)
  rw [bump_apply, bump_apply, sub_zero]

theorem measurable_bump_eval (g : Fin 4) :
    Measurable (fun z : Point 2 × TemperedField => z.2 (bump r t ht (act g z.1))) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun x (ω : TemperedField) => ω (bump r t ht (act g x))) ?_
    (fun x => (continuous_eval_const _).measurable)
  intro ω
  simp_rw [bump_shift r t ht (act g _)]
  exact (Coupling.continuous_shift_eval ω _).comp (continuous_act g)

theorem measurable_bump_readout (ν : CriticalState) (p : NormalizationTest) {a : ℝ}
    (P : Grid a) (R : ℝ) (g : Fin 4) :
    Measurable (fun z : Point 2 × SpinConfiguration =>
      readout ν p P R (bump r t ht (act g z.1)) z.2) := by
  have hm : Measurable (fun z : (Point 2 × SpinConfiguration) × Point 2 =>
      bump r t ht (act g z.1.1) z.2 * spinValue z.1.2 (P.site z.2)) := by
    refine Measurable.mul ?_ (spin_measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk (P.measurable.comp measurable_snd)))
    simp_rw [bump_apply]
    exact measurable_const.mul (r.test.continuous.measurable.comp
      ((measurable_const (a := t⁻¹)).smul (measurable_snd.sub
        ((continuous_act g).measurable.comp (measurable_fst.comp measurable_fst)))))
  exact measurable_const.mul
    (hm.stronglyMeasurable.integral_prod_right (ν := localVolume R)).measurable

end StressTensor.Orbit
end
