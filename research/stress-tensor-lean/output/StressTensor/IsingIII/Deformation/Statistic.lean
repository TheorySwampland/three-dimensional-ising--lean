module

public import StressTensor.IsingIII.Deformation.Event
public import StressTensor.IsingIII.Score.Gram
import StressTensor.IsingIII.Score.Continuum

/-! A statistic on a local field reads only finitely many pairs of
its coordinates. Its first two moments are obtained under the original
magnetic law, with a separate list of test functions for each map. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Deformation

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {I : Type} {m : ℕ}

private def statistic (u w : Fin m → I) (α : ℝ) (x : I → ℝ) : ℝ :=
  α * ∑ i, x (u i) * x (w i)

private theorem statistic_measurable (u w : Fin m → I) (α : ℝ) :
    Measurable (statistic u w α) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pi_apply (u i)).mul (measurable_pi_apply (w i)))

private theorem statistic_moments (h : IsMagneticCFTLimit ν z μ R Δ)
    (X : I → RealTest) (u w : Fin m → I) (α : ℝ) :
    let F := statistic u w α ∘ (fun (ψ : TemperedField) (t : I) => ψ (X t))
    MemLp F 2 μ.toMeasure ∧
      (∫ ψ, F ψ ∂μ.toMeasure) = ∑ i, α * mixedMoment μ ![X (u i), X (w i)] ∧
      variance F μ.toMeasure =
        ∑ i, ∑ j, α ^ 2 * Score.gram μ (X (u i)) (X (w i)) (X (u j)) (X (w j)) := by
  let A (i : Fin m) (ψ : TemperedField) := ψ (X (u i)) * ψ (X (w i))
  have hA (i : Fin m) : MemLp (A i) 2 μ.toMeasure := Score.pair_memLp h _ _
  have he : statistic u w α ∘ (fun (ψ : TemperedField) (t : I) => ψ (X t)) =
      α • ∑ i, A i := by
    funext ψ
    simp only [statistic, Function.comp_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, A]
  dsimp only
  rw [he]
  have hm : MemLp (∑ i, A i) 2 μ.toMeasure := memLp_finsetSum' _ fun i _ => hA i
  refine ⟨hm.const_smul α, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hA i).integrable (by simp))]
    simp only [Finset.mul_sum, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, A]
  · rw [variance_smul, variance_sum hA]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_eq_sub (hA i) (hA j)]
    simp [Score.gram, A, mixedMoment, Fin.prod_univ_four, Fin.prod_univ_two, mul_assoc]

/-- Finite arrays whose squared mean gap dominates both covariance
sums by arbitrarily large factors distinguish the two field laws. -/
theorem singular_of_array (h : IsMagneticCFTLimit ν z μ R Δ) (X Y : I → RealTest)
    (ha : ∀ M : ℝ, 0 ≤ M → ∃ (m : ℕ) (u w : Fin m → I) (α : ℝ),
      M * ((∑ i, ∑ j, α ^ 2 * Score.gram μ (X (u i)) (X (w i)) (X (u j)) (X (w j))) +
        (∑ i, ∑ j, α ^ 2 * Score.gram μ (Y (u i)) (Y (w i)) (Y (u j)) (Y (w j)))) <
        (∑ i, α * (mixedMoment μ ![Y (u i), Y (w i)] - mixedMoment μ ![X (u i), X (w i)])) ^ 2) :
    (μ.toMeasure.map (fun (ψ : TemperedField) (t : I) => ψ (X t))).MutuallySingular
      (μ.toMeasure.map (fun (ψ : TemperedField) (t : I) => ψ (Y t))) := by
  have hm (F : I → RealTest) :
      Measurable (fun (ψ : TemperedField) (t : I) => ψ (F t)) :=
    Measurable.of_eval fun t => (continuous_eval_const (F t)).measurable
  apply singular_of_tests μ.toMeasure (hm X) (hm Y)
  intro M hM
  obtain ⟨m,u,w,α,hgap⟩ := ha M hM
  obtain ⟨hx,hxm,hxv⟩ := statistic_moments h X u w α
  obtain ⟨hy,hym,hyv⟩ := statistic_moments h Y u w α
  refine ⟨statistic u w α, statistic_measurable u w α, hx, hy, ?_⟩
  rw [hxv, hyv]
  simp only [Function.comp_apply] at hxm hym
  rw [hym, hxm]
  simpa only [mul_sub, Finset.sum_sub_distrib] using hgap

end StressTensor.IsingIII.Deformation
end
