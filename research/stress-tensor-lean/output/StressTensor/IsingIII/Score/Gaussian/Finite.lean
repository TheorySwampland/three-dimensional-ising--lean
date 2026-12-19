module

public import StressTensor.IsingIII.Score.Gaussian.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each selected coordinate is integrated once. A linear coefficient
may remain on every coordinate outside the selected finite set. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open ProbabilityTheory MeasureTheory Filter

/-- A quadratic tilt on an arbitrary subset costs one copy of the scalar
bound per coordinate. The prefactor in the linear estimate occurs only once. -/
theorem gaussian_partial {m : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin m → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) {B q D : ℝ}
    (h : ∀ u : Fin m → ℝ,
      Integrable (fun ω => Real.exp (∑ i, u i * X i ω)) μ ∧
      (∫ ω, Real.exp (∑ i, u i * X i ω) ∂μ) ≤ 2 * Real.exp (B * ∑ i, (u i) ^ 2))
    (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hi : Integrable (fun g : ℝ => Real.exp (2 * B * q * g ^ 2)) (gaussianReal 0 1))
    (hg : (∫ g : ℝ, Real.exp (2 * B * q * g ^ 2) ∂gaussianReal 0 1) ≤ D)
    (s : Finset (Fin m)) (u : Fin m → ℝ) (hu : ∀ i ∈ s, u i = 0) :
    Integrable (fun ω => Real.exp (q * ∑ i ∈ s, (X i ω) ^ 2 + ∑ i, u i * X i ω)) μ ∧
      (∫ ω, Real.exp (q * ∑ i ∈ s, (X i ω) ^ 2 + ∑ i, u i * X i ω) ∂μ) ≤
        2 * Real.exp (B * ∑ i, (u i) ^ 2) * D ^ s.card := by
  induction s using Finset.induction_on generalizing u with
  | empty => simpa using h u
  | @insert i s his ih =>
    let b (ω : Ω) := q * ∑ j ∈ s, (X j ω) ^ 2 + ∑ j, u j * X j ω
    have hb : Measurable b := by
      exact (measurable_const.mul
        (Finset.measurable_fun_sum _ fun j _ => (hX j).pow_const 2)).add
        (Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hX j))
    have hb' (ω : Ω) :
        q * ∑ j ∈ insert i s, (X j ω) ^ 2 + ∑ j, u j * X j ω = b ω + q * (X i ω) ^ 2 := by
      rw [Finset.sum_insert his]
      unfold b
      ring
    simp only [hb', Finset.card_insert_of_notMem his, pow_succ D, ← mul_assoc]
    apply gaussian_step μ hb (hX i) hq _ hi hg
    · intro g
      let v (j : Fin m) := u j + if i = j then Real.sqrt (2 * q) * g else 0
      have hv (j : Fin m) (hj : j ∈ s) : v j = 0 := by
        have hne : i ≠ j := fun hij => his (hij ▸ hj)
        simp [v, hne, hu j (Finset.mem_insert_of_mem hj)]
      have he (ω : Ω) : q * ∑ j ∈ s, X j ω ^ 2 + ∑ j, v j * X j ω =
          b ω + Real.sqrt (2 * q) * g * X i ω := by
        simp only [v, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, b, add_assoc]
      have hvsq (j : Fin m) : v j ^ 2 =
          u j ^ 2 + if i = j then (Real.sqrt (2 * q) * g) ^ 2 else 0 := by
        by_cases hij : i = j
        · subst j
          simp [v, hu i (Finset.mem_insert_self _ _)]
        simp [v, hij]
      have hvsum : B * ∑ j, v j ^ 2 = B * ∑ j, u j ^ 2 + 2 * B * q * g ^ 2 := by
        simp only [hvsq, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * q)]
        ring
      have hstep := ih v hv
      simp only [he, hvsum, Real.exp_add (B * ∑ j, u j ^ 2)] at hstep
      exact ⟨hstep.1, hstep.2.trans_eq (by ring)⟩
    · positivity

end StressTensor.IsingIII.Score
end
