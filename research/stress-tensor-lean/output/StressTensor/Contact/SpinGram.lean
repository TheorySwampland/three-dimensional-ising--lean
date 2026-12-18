module

public import StressTensor.Contact.Gram
public import NonzeroQFT.SelectionInput
import Mathlib.Algebra.Order.Chebyshev
import NonzeroQFT.SelectionGibbs
import NonzeroQFT.InsertionFiniteWick
import NonzeroQFT.OSCorrelationPositivity
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! Square the labeled Wick inequality and sum over all microscopic
tuples, including repeated sites. The two-spin input is the bubble
on the same finite window. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory UniqueCFT.Mixing
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (spinCorrelation criticalBeta_nonneg hasFreeBoxWickBound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (correlate)

variable {V : Type} [Fintype V]

abbrev Leg (m : ℕ) := Fin m × Fin 2

def wickCost (m : ℕ) : ℝ :=
  ((2 : ℝ)^m * m.factorial)⁻¹ * Fintype.card (Equiv.Perm (Leg m))

theorem wickCost_nonneg (m : ℕ) : 0 ≤ wickCost m := by unfold wickCost; positivity

private theorem prod_reindex (m : ℕ) (q : V → V → ℝ) (π : Equiv.Perm (Leg m)) :
    (∑ z : Leg m → V, ∏ i : Fin m, q (z (π (i,0))) (z (π (i,1)))) =
      (∑ i, ∑ j, q i j)^m := by
  classical
  let e : (Leg m → V) ≃ (Fin m → V × V) :=
    (Equiv.arrowCongr π.symm (Equiv.refl V)).trans
      ((Equiv.curry (Fin m) (Fin 2) V).trans (Equiv.piCongrRight fun _ => finTwoArrowEquiv V))
  rw [← Fintype.sum_prod_type (f := fun ij : V × V => q ij.1 ij.2)]
  rw [← Fin.prod_const, Fintype.prod_sum]
  exact e.sum_comp (fun z => ∏ i, q (z i).1 (z i).2)

def spinWord {m : ℕ} (x : Fin m → Site) (σ : SpinConfiguration) := ∏ i, spinValue σ (x i)

theorem spinWord_local {S : Finset Site} {m : ℕ} {x : Fin m → Site} (h : ∀ i, x i ∈ S) :
    SpinLocal S (spinWord x) :=
  fun σ τ hs => Finset.prod_congr rfl fun i _ => by simp only [spinValue,hs _ (h i)]

private theorem leg_nonneg (ν : CriticalState) (m : ℕ) (x : Leg m → Site) :
    0 ≤ ∫ σ, ∏ i, spinValue σ (x i) ∂ν.val.toMeasure := by
  let e := (Fintype.equivFin (Leg m)).symm
  have h := ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.integral_prod_spinValue_nonneg
    ν.property criticalBeta_nonneg (x ∘ e)
  change 0 ≤ ∫ σ, ∏ i, spinValue σ ((x ∘ e) i) ∂ν.val.toMeasure at h
  have he (σ : SpinConfiguration) : (∏ i, spinValue σ ((x ∘ e) i)) = ∏ i, spinValue σ (x i) :=
    e.prod_comp (fun i => spinValue σ (x i))
  simpa only [he] using h

private theorem leg_wick (ν : CriticalState) (m : ℕ) (x : Leg m → Site) :
    (∫ σ, ∏ i, spinValue σ (x i) ∂ν.val.toMeasure)^2 ≤
      ((2 : ℝ)^m * m.factorial)⁻¹ ^ 2 * ↑(Fintype.card (Equiv.Perm (Leg m))) *
      ∑ π : Equiv.Perm (Leg m), ∏ i : Fin m,
        spinCorrelation ν (x (π (i,1)) - x (π (i,0)))^2 := by
  let q (π : Equiv.Perm (Leg m)) := ∏ i : Fin m, spinCorrelation ν (x (π (i,1)) - x (π (i,0)))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).hasSpinWickBound ν.property m x
  change (∫ σ, ∏ i, spinValue σ (x i) ∂ν.val.toMeasure) ≤
    ((2 : ℝ)^m * m.factorial)⁻¹ * ∑ π : Equiv.Perm (Leg m), ∏ i : Fin m,
      ∫ σ, spinValue σ (x (π (i,0))) * spinValue σ (x (π (i,1))) ∂ν.val.toMeasure at hw
  have hc (i j : Site) :
      (∫ σ, spinValue σ i * spinValue σ j ∂ν.val.toMeasure) = spinCorrelation ν (j-i) :=
    correlate ν i j
  simp only [hc] at hw
  apply (pow_le_pow_left₀ (leg_nonneg ν m x) hw 2).trans
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h : (∑ π, q π)^2 ≤ Fintype.card (Equiv.Perm (Leg m)) * ∑ π, q π ^ 2 := by
    rw [← Finset.card_univ]
    exact sq_sum_le_card_mul_sum_sq
  simpa only [q, Finset.prod_pow] using h

theorem spin_gram (ν : CriticalState) (m : ℕ) (x : V → Site) :
    (∑ p : Fin m → V, ∑ q : Fin m → V,
      (∫ σ, spinWord (x ∘ p) σ * spinWord (x ∘ q) σ ∂ν.val.toMeasure)^2) ≤
    wickCost m ^ 2 * (∑ i, ∑ j, spinCorrelation ν (x j - x i)^2)^m := by
  classical
  let e : (Leg m → V) ≃ (Fin m → V) × (Fin m → V) :=
    ((Equiv.curry (Fin m) (Fin 2) V).trans (Equiv.piCongrRight fun _ => finTwoArrowEquiv V)).trans
      (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => V) (fun _ => V))
  let I (z : Leg m → V) := (∫ σ, ∏ i, spinValue σ (x (z i)) ∂ν.val.toMeasure)^2
  have he : (∑ z, I z) = ∑ p : Fin m → V, ∑ q : Fin m → V,
      (∫ σ, spinWord (x ∘ p) σ * spinWord (x ∘ q) σ ∂ν.val.toMeasure)^2 := by
    rw [← Fintype.sum_prod_type (f := fun r : (Fin m → V) × (Fin m → V) =>
      (∫ σ, spinWord (x ∘ r.1) σ * spinWord (x ∘ r.2) σ ∂ν.val.toMeasure)^2)]
    refine Fintype.sum_equiv e _ _ fun z => ?_
    simp only [I, Fintype.prod_prod_type, Fin.prod_univ_two, Finset.prod_mul_distrib]
    rfl
  rw [← he]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun z _ => leg_wick ν m (x ∘ z))).trans_eq
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h (π : Equiv.Perm (Leg m)) := prod_reindex m
    (fun i j => spinCorrelation ν (x j - x i)^2) π
  simp only [Function.comp_apply, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, wickCost]
  ring

end StressTensor.Contact
end
