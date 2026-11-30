module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic

/-! Wick domination of spin correlations and its consequence for finite nonnegative smearings. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory

/-- The Ising Gaussian upper bound (Aizenman, 1982, Theorem 12.1) for even spin products
indexed by insertion labels, allowing repeated sites. Permuting the labels counts each pairing
`2^k * k!` times, from ordering the pairs and ordering the two labels within each pair. -/
def HasSpinWickBound (ν : ProbabilityMeasure SpinConfiguration) : Prop :=
  ∀ (k : ℕ) (z : Fin k × Fin 2 → Site),
    (∫ σ, ∏ i, spinValue σ (z i) ∂ν.toMeasure) ≤
      ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∑ π : Equiv.Perm (Fin k × Fin 2),
        ∏ l : Fin k, ∫ σ, spinValue σ (z (π (l, 0))) * spinValue σ (z (π (l, 1))) ∂ν.toMeasure

private theorem integral_spinSum_pow {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    (ν : ProbabilityMeasure SpinConfiguration) (site : V → Site) (w : V → ℝ) :
    (∫ σ, (∑ x, w x * spinValue σ (site x)) ^ Fintype.card ι ∂ν.toMeasure) =
      ∑ z : ι → V, (∏ i, w (z i)) * ∫ σ, ∏ i, spinValue σ (site (z i)) ∂ν.toMeasure := by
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
  have hpow (σ : SpinConfiguration) :
      (∑ x, w x * spinValue σ (site x)) ^ Fintype.card ι =
        ∑ z : ι → V, (∏ i, w (z i)) * P z σ := by
    rw [← Finset.card_univ, ← Finset.prod_const, Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib, P]
  simp_rw [hpow]
  rw [integral_finsetSum _ (fun z _ => (hP z).const_mul _)]
  simp_rw [integral_const_mul, P]

private theorem sum_pair_products {V : Type*} [Fintype V] (q : V → V → ℝ) (k : ℕ) :
    (∑ z : Fin k × Fin 2 → V, ∏ l : Fin k, q (z (l, 0)) (z (l, 1))) =
      (∑ xy : V × V, q xy.1 xy.2) ^ k := by
  classical
  let e : (Fin k × Fin 2 → V) ≃ (Fin k → V × V) :=
    (Equiv.curry (Fin k) (Fin 2) V).trans (Equiv.piCongrRight fun _ => finTwoArrowEquiv V)
  rw [← Fin.prod_const, Fintype.prod_sum]
  exact e.sum_comp (fun z => ∏ l, q (z l).1 (z l).2)

private theorem sum_weighted_pair_products {V : Type*} [Fintype V]
    (w : V → ℝ) (corr : V → V → ℝ) (k : ℕ) (π : Equiv.Perm (Fin k × Fin 2)) :
    (∑ z : Fin k × Fin 2 → V, (∏ i, w (z i)) *
      ∏ l : Fin k, corr (z (π (l, 0))) (z (π (l, 1)))) =
      (∑ xy : V × V, (w xy.1 * w xy.2) * corr xy.1 xy.2) ^ k := by
  classical
  let q (x y : V) := (w x * w y) * corr x y
  let e : (Fin k × Fin 2 → V) ≃ (Fin k × Fin 2 → V) := Equiv.arrowCongr π.symm (.refl V)
  calc
    _ = ∑ z : Fin k × Fin 2 → V, ∏ l : Fin k, q (e z (l, 0)) (e z (l, 1)) := by
      apply Finset.sum_congr rfl
      intro z _
      have hw := Equiv.prod_comp π (fun i => w (z i))
      rw [← hw, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      simp only [Fin.prod_univ_two, q, e, Equiv.arrowCongr_apply, Equiv.symm_symm,
        Equiv.refl_apply, Function.comp_apply]
    _ = ∑ z : Fin k × Fin 2 → V, ∏ l : Fin k, q (z (l, 0)) (z (l, 1)) :=
      e.sum_comp (fun z => ∏ l : Fin k, q (z (l, 0)) (z (l, 1)))
    _ = _ := sum_pair_products q k

/-- The spin Wick bound gives the Gaussian even-moment bound for a finite sum with nonnegative
coefficients. The second moment on the right uses the same sum and spin law. -/
theorem HasSpinWickBound.integral_finset_spin_pow_le {ν : ProbabilityMeasure SpinConfiguration}
    (h : HasSpinWickBound ν) (Λ : Finset Site) (w : Site → ℝ) (hw : ∀ x ∈ Λ, 0 ≤ w x) (k : ℕ) :
    (∫ σ, (∑ x ∈ Λ, w x * spinValue σ x) ^ (2 * k) ∂ν.toMeasure) ≤
      ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * k.factorial) *
        (∫ σ, (∑ x ∈ Λ, w x * spinValue σ x) ^ 2 ∂ν.toMeasure) ^ k := by
  classical
  let I := Fin k × Fin 2
  let s (x : Λ) : Site := x.val
  let u (x : Λ) : ℝ := w (s x)
  let X (σ : SpinConfiguration) : ℝ := ∑ x : Λ, u x * spinValue σ (s x)
  let W (z : I → Λ) : ℝ := ∏ i, u (z i)
  let corr (x y : Λ) : ℝ := ∫ σ, spinValue σ (s x) * spinValue σ (s y) ∂ν.toMeasure
  let P (z : I → Λ) (π : Equiv.Perm I) : ℝ := ∏ l : Fin k, corr (z (π (l, 0))) (z (π (l, 1)))
  let V : ℝ := ∫ σ, X σ ^ 2 ∂ν.toMeasure
  let B : ℝ := (2 : ℝ) ^ k * k.factorial
  have hX (σ : SpinConfiguration) : X σ = ∑ x ∈ Λ, w x * spinValue σ x := by
    simp only [X, u, s, Finset.univ_eq_attach]
    exact Finset.sum_attach Λ (fun x => w x * spinValue σ x)
  simp_rw [← hX]
  change (∫ σ, X σ ^ (2 * k) ∂ν.toMeasure) ≤ ((2 * k).factorial : ℝ) / B * V ^ k
  have hcard : Fintype.card I = 2 * k := by simp [I, Fintype.card_prod, Nat.mul_comm]
  have hpair : (∑ xy : Λ × Λ, (u xy.1 * u xy.2) * corr xy.1 xy.2) = V := by
    rw [← (finTwoArrowEquiv (↑Λ)).sum_comp (fun xy => (u xy.1 * u xy.2) * corr xy.1 xy.2)]
    change (∑ z : Fin 2 → Λ, (u (z 0) * u (z 1)) * corr (z 0) (z 1)) = V
    simpa only [Fintype.card_fin, Fin.prod_univ_two, V, X, corr] using
      (integral_spinSum_pow (ι := Fin 2) ν s u).symm
  have hperm (π : Equiv.Perm I) : (∑ z : I → Λ, W z * P z π) = V ^ k := by
    rw [sum_weighted_pair_products u corr k π, hpair]
  calc
    _ = ∑ z : I → Λ, W z * ∫ σ, ∏ i, spinValue σ (s (z i)) ∂ν.toMeasure := by
      rw [← hcard]
      exact integral_spinSum_pow ν s u
    _ ≤ ∑ z : I → Λ, W z * (B⁻¹ * ∑ π : Equiv.Perm I, P z π) := by
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul_of_nonneg_left (h k (s ∘ z))
        (Finset.prod_nonneg fun i _ => hw _ (z i).property)
    _ = ∑ z : I → Λ, B⁻¹ * ∑ π : Equiv.Perm I, W z * P z π := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.mul_sum, mul_left_comm]
    _ = B⁻¹ * ∑ π : Equiv.Perm I, ∑ z : I → Λ, W z * P z π := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = ((2 * k).factorial : ℝ) / B * V ^ k := by
      simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, hcard, nsmul_eq_mul]
      rw [div_eq_mul_inv]
      ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
