module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Uniqueness from monomial moments on the unit interval. -/

public section

open MeasureTheory
open scoped Polynomial

namespace NonzeroQFT

/-- The monomial moments determine a finite measure on the unit interval. -/
theorem unitInterval_eq_of_moments {μ ν : FiniteMeasure (Set.Icc (0 : ℝ) 1)}
    (h : ∀ n : ℕ, (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(μ : Measure _)) =
      (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ν : Measure _))) : μ = ν := by
  let I := Set.Icc (0 : ℝ) 1
  have hcontinuous (ρ : FiniteMeasure I) :
      Continuous fun f : C(I, ℝ) => ∫ x, f x ∂(ρ : Measure I) := by
    let toL1 := ContinuousMap.toLp (E := ℝ) 1 (ρ : Measure I) ℝ
    have hc := (MeasureTheory.continuous_integral (μ := (ρ : Measure I)) (G := ℝ)).comp
      toL1.continuous
    refine hc.congr fun f => ?_
    exact integral_congr_ae (ContinuousMap.coeFn_toLp (ρ : Measure I) f)
  have hintegrable (ρ : FiniteMeasure I) (p : ℝ[X]) :
      Integrable (fun x : I => p.eval (x : ℝ)) (ρ : Measure I) :=
    (ContinuousMap.equivBoundedOfCompact I ℝ (p.toContinuousMapOn I)).integrable _
  have hpolynomial (p : ℝ[X]) :
      (∫ x : I, p.eval (x : ℝ) ∂(μ : Measure I)) =
        (∫ x : I, p.eval (x : ℝ) ∂(ν : Measure I)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, integral_add (hintegrable _ p) (hintegrable _ q), hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      rw [integral_const_mul a (fun x : I => (x : ℝ) ^ n),
        integral_const_mul a (fun x : I => (x : ℝ) ^ n), h n]
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  let E : Set C(I, ℝ) :=
    {g | (∫ x, g x ∂(μ : Measure I)) = (∫ x, g x ∂(ν : Measure I))}
  have hclosed : IsClosed E := isClosed_eq (hcontinuous μ) (hcontinuous ν)
  have hsubset : (polynomialFunctions I : Set C(I, ℝ)) ⊆ E := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    exact hpolynomial p
  have hmem : f.toContinuousMap ∈ closure (polynomialFunctions I : Set C(I, ℝ)) :=
    continuousMap_mem_polynomialFunctions_closure 0 1 f.toContinuousMap
  exact closure_minimal hsubset hclosed hmem

end NonzeroQFT
