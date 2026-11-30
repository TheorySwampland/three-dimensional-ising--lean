module

public import NonzeroQFT.Moment

/-! Uniform mixed moment bounds from moments of one smeared field at a time. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory

private lemma sq_prod_le_sum_even_pow {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) :
    (∏ i, x i) ^ 2 ≤ ∑ i, (x i) ^ (2 * n) := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => (x i) ^ 2)
    Finset.univ_nonempty
  calc
    (∏ i, x i) ^ 2 = ∏ i, (x i) ^ 2 := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ _i : Fin n, (x k) ^ 2 :=
      Finset.prod_le_prod₀ (fun i _ => sq_nonneg (x i)) hmax
    _ = (x k) ^ (2 * n) := by rw [Fin.prod_const, pow_mul]
    _ ≤ ∑ i, (x i) ^ (2 * n) := by
      apply Finset.single_le_sum _ hk
      intro i _
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg (x i)) n

/-- Uniform even moments for each test control the second moments of all finite products. -/
theorem HasUniformProbeMomentBounds.of_even_marginals {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ}
    (h : ∀ (k : ℕ) (f : RealTest), ∃ C : ℝ, ∀ j,
      Integrable (fun ω : TemperedField => (ω f) ^ (2 * k)) (probeFieldLaw ν p (a j)).toMeasure ∧
      (∫ ω : TemperedField, (ω f) ^ (2 * k) ∂(probeFieldLaw ν p (a j)).toMeasure) ≤ C) :
    HasUniformProbeMomentBounds ν p a := by
  intro n f
  cases n with
  | zero => exact ⟨1, fun j => by simp⟩
  | succ n =>
    choose C hC using fun i : Fin (n + 1) => h (n + 1) (f i)
    refine ⟨∑ i, C i, fun j => ?_⟩
    let g (ω : TemperedField) : ℝ := ∏ i, ω (f i)
    let power (i : Fin (n + 1)) (ω : TemperedField) : ℝ := (ω (f i)) ^ (2 * (n + 1))
    have hg : Continuous g := continuous_finsetProd _ fun i _ => continuous_eval_const (f i)
    have hi (i : Fin (n + 1)) : Integrable (power i) (probeFieldLaw ν p (a j)).toMeasure :=
      (hC i j).1
    have hsum := integrable_finsetSum Finset.univ fun i _ => hi i
    have hle (ω : TemperedField) : g ω ^ 2 ≤ ∑ i, power i ω :=
      sq_prod_le_sum_even_pow (fun i => ω (f i))
    have hsq := hsum.mono_nonneg (hg.pow 2).measurable.aestronglyMeasurable
      (Eventually.of_forall fun ω => sq_nonneg (g ω)) (Eventually.of_forall hle)
    refine ⟨hsq, (integral_mono hsq hsum hle).trans ?_⟩
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_le_sum fun i _ => (hC i j).2

end ConstructiveQFT.Model.Ising3D.ScalingLimit
