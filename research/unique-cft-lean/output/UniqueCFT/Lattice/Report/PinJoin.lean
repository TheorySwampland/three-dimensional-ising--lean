module

public import UniqueCFT.Lattice.Report.Forget
public import UniqueCFT.Lattice.Report.Collar.Pins
public import UniqueCFT.Lattice.Report.Collar.Microscopic
import Mathlib.Tactic.Ring

/-! Exact identities for adjoining disjoint hard records and dropping
a likelihood which becomes constant once its record has been fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Mixing MeasureTheory QFTModel.Ising3D
open Entropy (Pattern readPattern cylinder measurableSet_cylinder)
open Collar (givenPins pin joint joint_cylinder)
open scoped Classical

variable (ν : CriticalState) {A S : Finset Site}
    {X Y f : SpinConfiguration → ℝ} {ε : ℝ}

def CompareOn (A : Finset Site) (X Y f : SpinConfiguration → ℝ) (ε : ℝ) : Prop :=
  ∀ a : Pattern A, 0 < (∫ σ in cylinder a, X σ ∂ν.val.toMeasure) →
    0 < (∫ σ in cylinder a, Y σ ∂ν.val.toMeasure) →
    |givenPins ν a X f - givenPins ν a Y f| ≤ ε

theorem givenPins_eq_weighted (a : Pattern A) (X f : SpinConfiguration → ℝ) :
    givenPins ν a X f = weightedMean ν (fun σ => X σ * pin a σ) f := by
  unfold givenPins weightedMean
  simp_rw [mul_assoc, Collar.pin_test ν a, Collar.pin_integral ν a]

theorem integral_pin_join (hd : Disjoint S A) (s : Pattern S) (a : Pattern A)
    (X : SpinConfiguration → ℝ) :
    (∫ σ in cylinder a, X σ * pin s σ ∂ν.val.toMeasure) =
      ∫ σ in cylinder (joint hd s a), X σ ∂ν.val.toMeasure := by
  rw [joint_cylinder, ← Measure.restrict_restrict (measurableSet_cylinder s)]
  rw [← integral_indicator (measurableSet_cylinder s)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  by_cases h : readPattern S σ = s <;> simp [pin, Set.indicator, Entropy.cylinder, h]

theorem givenPins_join (hd : Disjoint S A) (s : Pattern S) (a : Pattern A)
    (X f : SpinConfiguration → ℝ) :
    givenPins ν a (fun σ => X σ * pin s σ) f = givenPins ν (joint hd s a) X f := by
  unfold givenPins
  simp_rw [mul_right_comm (X _) (pin s _) (f _), integral_pin_join ν hd]

theorem CompareOn.join {ν : CriticalState} (h : CompareOn ν (S ∪ A) X Y f ε)
    (hd : Disjoint S A) (s : Pattern S) :
    CompareOn ν A (fun σ => X σ * pin s σ) (fun σ => Y σ * pin s σ) f ε := by
  intro a hx hy
  rw [integral_pin_join ν hd] at hx hy
  rw [givenPins_join ν hd, givenPins_join ν hd]
  exact h _ hx hy

theorem CompareOn.empty {ν : CriticalState} (h : CompareOn ν ∅ X Y f ε)
    (hx : 0 < ∫ σ, X σ ∂ν.val.toMeasure) (hy : 0 < ∫ σ, Y σ ∂ν.val.toMeasure) :
    |weightedMean ν X f - weightedMean ν Y f| ≤ ε := by
  let x : Pattern (∅ : Finset Site) := fun _ => false
  have he : cylinder x = Set.univ :=
    Set.eq_univ_of_forall fun _ => funext fun i => (Finset.notMem_empty _ i.property).elim
  have ho := h x (by rwa [he, setIntegral_univ]) (by rwa [he, setIntegral_univ])
  unfold givenPins at ho
  simp only [he, setIntegral_univ] at ho
  exact ho

theorem pin_mul_local (a : Pattern A) (X : SpinConfiguration → ℝ)
    {K : SpinConfiguration → ℝ} (hk : SpinLocal A K) :
    (∫ σ in cylinder a, X σ * K σ ∂ν.val.toMeasure) =
      (∫ σ in cylinder a, X σ ∂ν.val.toMeasure) * K (extendSpin A a) := by
  rw [← integral_mul_const]
  apply setIntegral_congr_fun (measurableSet_cylinder a)
  intro σ hσ
  change readPattern A σ = a at hσ
  rw [← hσ]
  exact congrArg (X σ * ·) (hk.factor σ).symm

theorem pin_mul_positive (a : Pattern A) {K : SpinConfiguration → ℝ}
    (hk : SpinLocal A K) (hn : ∀ σ, 0 ≤ K σ)
    (hx : 0 < ∫ σ in cylinder a, X σ * K σ ∂ν.val.toMeasure) :
    0 < ∫ σ in cylinder a, X σ ∂ν.val.toMeasure := by
  rw [pin_mul_local ν a X hk] at hx
  exact pos_of_mul_pos_left hx (hn _)

theorem givenPins_cancel (a : Pattern A) {K : SpinConfiguration → ℝ}
    (hk : SpinLocal A K)
    (hx : 0 < ∫ σ in cylinder a, X σ * K σ ∂ν.val.toMeasure) :
    givenPins ν a (fun σ => X σ * K σ) f = givenPins ν a X f := by
  rw [pin_mul_local ν a X hk] at hx
  have hpos := right_ne_zero_of_mul hx.ne'
  unfold givenPins
  simp_rw [mul_right_comm (X _) (K _) (f _), pin_mul_local ν a _ hk, mul_div_mul_right _ _ hpos]

end UniqueCFT.Report
end
