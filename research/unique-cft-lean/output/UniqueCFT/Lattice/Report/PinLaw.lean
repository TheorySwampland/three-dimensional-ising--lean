module

public import UniqueCFT.Lattice.Report.PinMean

/-! The law of a revealed spin pattern under a nonnegative posterior
weight. This table can have zero entries, so the decomposition never
divides by an unverified probability of an individual outcome. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D
open Entropy (Pattern cylinder readPattern measurableSet_cylinder)
open Collar (givenPins)

variable (ν : CriticalState) {A B S : Finset Site} {X f : SpinConfiguration → ℝ}

def pinLaw (X : SpinConfiguration → ℝ) (A : Finset Site) (a : Pattern A) : ℝ :=
  (∫ σ in cylinder a, X σ ∂ν.val.toMeasure) / (∫ σ, X σ ∂ν.val.toMeasure)

theorem pinLaw_nonneg (hx : ∀ σ, 0 ≤ X σ) (a : Pattern A) : 0 ≤ pinLaw ν X A a :=
  div_nonneg (integral_nonneg hx) (integral_nonneg hx)

theorem pinLaw_pos (a : Pattern A) (hp : 0 < ∫ σ, X σ ∂ν.val.toMeasure)
    (h : 0 < pinLaw ν X A a) : 0 < ∫ σ in cylinder a, X σ ∂ν.val.toMeasure :=
  (div_pos_iff_of_pos_right hp).mp h

theorem pinLaw_total (A : Finset Site) (lx : SpinLocal B X)
    (hp : 0 < ∫ σ, X σ ∂ν.val.toMeasure) :
    ∑ a, pinLaw ν X A a = 1 := by
  simp only [pinLaw, ← Finset.sum_div, sum_pattern_integrals ν A (lx.integrable ν.val),
    div_self hp.ne']

theorem pinLaw_average (lx : SpinLocal B X) (g : Pattern A → ℝ) :
    ∑ a, pinLaw ν X A a * g a = weightedMean ν X (g ∘ readPattern A) := by
  have lg : SpinLocal A (g ∘ readPattern A) :=
    fun σ τ h => congrArg g (Transfer.reads_pattern A σ τ h)
  simp only [pinLaw, div_mul_eq_mul_div, ← Finset.sum_div, weightedMean]
  rw [← sum_pattern_integrals ν A ((lx.product lg).integrable ν.val)]
  apply congrArg (· / _)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_mul_const]
  exact setIntegral_congr_fun (measurableSet_cylinder a) fun _ ha =>
    congrArg (fun z => _ * g z) (Eq.symm ha)

theorem pinLaw_tower (A : Finset Site) (lx : SpinLocal B X) (lf : SpinLocal S f)
    (hx : ∀ σ, 0 ≤ X σ) (hf : ∀ σ, |f σ| ≤ 1)
    (hp : 0 < ∫ σ, X σ ∂ν.val.toMeasure) :
    ∑ a, pinLaw ν X A a * givenPins ν a X f = weightedMean ν X f := by
  let g := fun a : Pattern A => givenPins ν a X f
  rw [pinLaw_average ν lx g]
  have h := weightedMean_pins ν lx lf hx hf hp g (ε := 0) (fun _ _ => by simp [g])
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

theorem weightedMean_abs_le (lx : SpinLocal B X) (lf : SpinLocal S f)
    (hx : ∀ σ, 0 ≤ X σ) (hf : ∀ σ, |f σ| ≤ 1) : |weightedMean ν X f| ≤ 1 := by
  let a : Pattern (∅ : Finset Site) := fun _ => false
  have he : cylinder a = Set.univ :=
    Set.eq_univ_of_forall fun _ => funext fun i => (Finset.notMem_empty _ i.property).elim
  have h := givenPins_le ν a lx lf hx hf
  unfold givenPins at h
  simp only [he, setIntegral_univ] at h
  exact h

end UniqueCFT.Report
end
