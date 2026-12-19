module

public import StressTensor.IsingIII.RadialSpin.Odd.Flux.Basic
import Mathlib.Tactic.Ring

/-! Multiplying a compactly supported test by two coordinates preserves
its support. The first derivative exposes two linear weights and one
remaining derivative of the test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Flux

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff

variable {U : Set (Point 2)} {f : RealTest} {V w : Point 2 → ℝ}
    (hf : HasCompactSupport (f : Point 2 → ℝ))

/-- The polynomial factor needs no bound outside the support of f. -/
theorem integrable_weight (hV : ContinuousOn V U) (hw : Continuous w)
    (hc : HasCompactSupport (f : Point 2 → ℝ)) (hs : tsupport (f : Point 2 → ℝ) ⊆ U) :
    Integrable (fun x => V x * (w x * f x)) volume := by
  have hi : IntegrableOn (fun x => V x * (w x * f x)) (tsupport (f : Point 2 → ℝ)) volume :=
    ContinuousOn.integrableOn_compact hc
      ((hV.mono hs).mul (hw.mul f.continuous).continuousOn)
  exact hi.integrable_of_forall_notMem_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

theorem partial_support (s : Fin 3) (f : RealTest) :
    tsupport ⇑(partialTest s f) ⊆ tsupport (f : Point 2 → ℝ) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (by rw [Ward.partial_apply, fderiv_of_notMem_tsupport ℝ hn, zero_apply])

def quadratic (hf : HasCompactSupport (f : Point 2 → ℝ)) (a c : Fin 3) : RealTest :=
  let g := fun x : Point 2 => x a * x c * f x
  have hg : HasCompactSupport g := hf.mul_left
  have hd : ContDiff ℝ ∞ g :=
    ((contDiff_apply ℝ _ a).mul (contDiff_apply ℝ _ c)).mul f.smooth'
  hg.toSchwartzMap hd

theorem quadratic_compact (a c : Fin 3) :
    HasCompactSupport (quadratic hf a c : Point 2 → ℝ) :=
  hf.mul_left (f := fun x : Point 2 => x a * x c)

theorem quadratic_support (a c : Fin 3) :
    tsupport ⇑(quadratic hf a c) ⊆ tsupport (f : Point 2 → ℝ) :=
  tsupport_mul_subset_right (f := fun x : Point 2 => x a * x c)

private theorem derivative (a c s : Fin 3) (x : Point 2) :
    partialTest s (quadratic hf a c) x =
      (Pi.single s 1 : Point 2) a * (x c * f x) +
      (Pi.single s 1 : Point 2) c * (x a * f x) +
      x a * x c * partialTest s f x := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) a x).fun_mul
    (hasFDerivAt_apply c x)).fun_mul (f.differentiable x).hasFDerivAt
  rw [Ward.partial_apply, Ward.partial_apply,
    show (quadratic hf a c : Point 2 → ℝ) = (fun x => x a * x c * f x) from rfl, hd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private theorem integral_derivative (hV : ContinuousOn V U) (hs : tsupport ⇑f ⊆ U)
    (a c s : Fin 3) :
    (∫ x, V x * partialTest s (quadratic hf a c) x) =
      (Pi.single s 1 : Point 2) a * (∫ x, V x * (x c * f x)) +
      (Pi.single s 1 : Point 2) c * (∫ x, V x * (x a * f x)) +
      ∫ x, V x * (x a * x c * partialTest s f x) := by
  have hi := (integrable_weight hV (continuous_apply c) hf hs).const_mul
    ((Pi.single s 1 : Point 2) a)
  have hj := (integrable_weight hV (continuous_apply a) hf hs).const_mul
    ((Pi.single s 1 : Point 2) c)
  have hk := integrable_weight hV ((continuous_apply a).mul (continuous_apply c))
    (Ward.partial_compact s hf) ((partial_support s f).trans hs)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
  erw [← integral_add (hi.add hj) hk]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.mul_apply, derivative]
  ring

theorem quadratic_sum {v : Fin 3 → Point 2 → ℝ} (hv : ∀ s, ContinuousOn (v s) U)
    (hs : tsupport ⇑f ⊆ U) (a c : Fin 3) :
    (∑ s, ∫ x, v s x * partialTest s (quadratic hf a c) x) =
      (∫ x, v a x * (x c * f x)) + (∫ x, v c x * (x a * f x)) +
      ∑ s, ∫ x, v s x * (x a * x c * partialTest s f x) := by
  simp_rw [fun s => integral_derivative hf (hv s) hs a c s, Finset.sum_add_distrib]
  simp [Pi.single_apply, ite_mul]

end StressTensor.IsingIII.RadialSpin.Odd.Flux
end
