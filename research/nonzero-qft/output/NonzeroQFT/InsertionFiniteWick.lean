module

public import NonzeroQFT.CurrentStep
public import NonzeroQFT.OSCorrelationPositivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic

/-! A multilinear Wick bound for finite smeared critical spins with signed coefficients. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory

private theorem integral_prod_spin_sum {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    (ν : ProbabilityMeasure SpinConfiguration) (site : V → Site) (w : ι → V → ℝ) :
    (∫ σ, ∏ i, (∑ v, w i v * spinValue σ (site v)) ∂ν.toMeasure) =
      ∑ z : ι → V, (∏ i, w i (z i)) * ∫ σ, ∏ i, spinValue σ (site (z i)) ∂ν.toMeasure := by
  let P (z : ι → V) (σ : SpinConfiguration) : ℝ := ∏ i, spinValue σ (site (z i))
  have hP (z : ι → V) : Integrable (P z) ν.toMeasure := by
    have hm : Measurable (P z) := by
      apply Finset.measurable_prod
      intro i _
      exact (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
        (measurable_pi_apply (site (z i)))
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun σ => ?_)
    have hspin (x : Site) : ‖spinValue σ x‖ = 1 := by unfold spinValue; split <;> norm_num
    simp [P, norm_prod, hspin]
  have hexpand (σ : SpinConfiguration) :
      (∏ i, (∑ v, w i v * spinValue σ (site v))) =
        ∑ z : ι → V, (∏ i, w i (z i)) * P z σ := by
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib, P]
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun z _ => (hP z).const_mul _)]
  simp_rw [integral_const_mul, P]

private theorem sum_spin_pair_integral {V : Type*} [Fintype V]
    (ν : ProbabilityMeasure SpinConfiguration) (site : V → Site) (a b : V → ℝ) :
    (∑ xy : V × V, (a xy.1 * b xy.2) *
      ∫ σ, spinValue σ (site xy.1) * spinValue σ (site xy.2) ∂ν.toMeasure) =
      ∫ σ, (∑ v, a v * spinValue σ (site v)) * (∑ v, b v * spinValue σ (site v)) ∂ν.toMeasure := by
  let w (i : Fin 2) : V → ℝ := if i = 0 then a else b
  rw [← (finTwoArrowEquiv V).sum_comp (fun xy => (a xy.1 * b xy.2) *
    ∫ σ, spinValue σ (site xy.1) * spinValue σ (site xy.2) ∂ν.toMeasure)]
  change (∑ z : Fin 2 → V, (a (z 0) * b (z 1)) *
    ∫ σ, spinValue σ (site (z 0)) * spinValue σ (site (z 1)) ∂ν.toMeasure) = _
  simpa [Fin.prod_univ_two, w] using (integral_prod_spin_sum ν site w).symm

private theorem sum_labelled_weighted_pair_products {V : Type*} [Fintype V]
    (k : ℕ) (w : (Fin k × Fin 2) → V → ℝ) (corr : V → V → ℝ)
    (π : Equiv.Perm (Fin k × Fin 2)) :
    (∑ z : Fin k × Fin 2 → V, (∏ i, w i (z i)) *
      ∏ l : Fin k, corr (z (π (l, 0))) (z (π (l, 1)))) =
      ∏ l : Fin k, ∑ xy : V × V,
        (w (π (l, 0)) xy.1 * w (π (l, 1)) xy.2) * corr xy.1 xy.2 := by
  classical
  let q (l : Fin k) (x y : V) := (w (π (l, 0)) x * w (π (l, 1)) y) * corr x y
  let e : (Fin k × Fin 2 → V) ≃ (Fin k × Fin 2 → V) := Equiv.arrowCongr π.symm (.refl V)
  let p : (Fin k × Fin 2 → V) ≃ (Fin k → V × V) :=
    (Equiv.curry (Fin k) (Fin 2) V).trans (Equiv.piCongrRight fun _ => finTwoArrowEquiv V)
  calc
    _ = ∑ z : Fin k × Fin 2 → V, ∏ l : Fin k, q l (e z (l, 0)) (e z (l, 1)) := by
      apply Finset.sum_congr rfl
      intro z _
      have hw := Equiv.prod_comp π (fun i => w i (z i))
      rw [← hw, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      simp only [Fin.prod_univ_two, q, e, Equiv.arrowCongr_apply, Equiv.symm_symm,
        Equiv.refl_apply, Function.comp_apply]
    _ = ∑ z : Fin k × Fin 2 → V, ∏ l : Fin k, q l (z (l, 0)) (z (l, 1)) :=
      e.sum_comp (fun z => ∏ l : Fin k, q l (z (l, 0)) (z (l, 1)))
    _ = _ := by
      change _ = ∏ l : Fin k, ∑ xy : V × V, q l xy.1 xy.2
      rw [Fintype.prod_sum]
      exact p.sum_comp (fun z => ∏ l, q l (z l).1 (z l).2)

/-- Gaussian domination for finite labelled spin smearings. Each signed coefficient
is dominated by its own envelope, and each paired factor is the actual critical
two-point moment of the corresponding two envelopes. -/
theorem CriticalState.abs_integral_prod_spin_smear_le_wick
    (ν : CriticalState) {V : Type*} [Fintype V] (k : ℕ) (site : V → Site)
    (w W : (Fin k × Fin 2) → V → ℝ) (hw : ∀ i v, |w i v| ≤ W i v) :
    |∫ σ, ∏ i, (∑ v, w i v * spinValue σ (site v)) ∂ν.val.toMeasure| ≤
      ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∑ π : Equiv.Perm (Fin k × Fin 2),
        ∏ l : Fin k, ∫ σ,
          (∑ v, W (π (l, 0)) v * spinValue σ (site v)) *
          (∑ v, W (π (l, 1)) v * spinValue σ (site v)) ∂ν.val.toMeasure := by
  classical
  let I := Fin k × Fin 2
  let M (z : I → V) := ∫ σ, ∏ i, spinValue σ (site (z i)) ∂ν.val.toMeasure
  let C (x y : V) := ∫ σ, spinValue σ (site x) * spinValue σ (site y) ∂ν.val.toMeasure
  let P (z : I → V) (π : Equiv.Perm I) :=
    ∏ l : Fin k, C (z (π (l, 0))) (z (π (l, 1)))
  let B := (2 : ℝ) ^ k * k.factorial
  have hM (z : I → V) : 0 ≤ M z := by
    let e : Fin (k * 2) ≃ I := finProdFinEquiv.symm
    have hprod (σ : SpinConfiguration) :
        (∏ i, spinValue σ (site (z (e i)))) = ∏ i, spinValue σ (site (z i)) :=
      e.prod_comp (fun i => spinValue σ (site (z i)))
    simpa only [hprod, M] using
      ν.property.integral_prod_spinValue_nonneg criticalBeta_nonneg (fun i => site (z (e i)))
  have hW (i : I) (v : V) : 0 ≤ W i v := (abs_nonneg _).trans (hw i v)
  have hwick := (hasFreeBoxWickBound criticalBeta_nonneg).hasSpinWickBound ν.property
  rw [integral_prod_spin_sum]
  calc
    _ ≤ ∑ z : I → V, |(∏ i, w i (z i)) * M z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : I → V, (∏ i, W i (z i)) * (B⁻¹ * ∑ π : Equiv.Perm I, P z π) := by
      apply Finset.sum_le_sum
      intro z _
      rw [abs_mul, Finset.abs_prod, abs_of_nonneg (hM z)]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hw i (z i)))
        (hwick k (site ∘ z)) (hM z) (Finset.prod_nonneg fun i _ => hW i (z i))
    _ = ∑ z : I → V, B⁻¹ * ∑ π : Equiv.Perm I, (∏ i, W i (z i)) * P z π := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.mul_sum, mul_left_comm]
    _ = B⁻¹ * ∑ π : Equiv.Perm I, ∑ z : I → V, (∏ i, W i (z i)) * P z π := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      rw [show (∑ z : I → V, (∏ i, W i (z i)) * P z π) = _ from
        sum_labelled_weighted_pair_products k W C π]
      apply Finset.prod_congr rfl
      intro l _
      exact sum_spin_pair_integral ν.val site _ _

end ConstructiveQFT.Model.Ising3D.ScalingLimit
