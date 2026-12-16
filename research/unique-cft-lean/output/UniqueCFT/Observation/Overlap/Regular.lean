module

public import UniqueCFT.Observation.Collision.Kernel

/-! Mesh-dependent square integrability of the collision terms. No
bound is required to remain uniform when the microscopic mesh changes.
The velocity only needs to be bounded on the actual location domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision.Signals

open MeasureTheory

variable {B Ω X : Type*} [MeasurableSpace B] [MeasurableSpace X] [Fintype Ω]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {μ : Measure X} [IsFiniteMeasure μ]
    {p : B → Ω → ℝ} {v : X → ℝ} {n : ℕ}

/-- A bounded posterior average times the velocity at a prescribed label. -/
private theorem weighted_memLp
    (mp : ∀ σ, Measurable (fun b => p b σ)) (hp : ∀ b σ, 0 ≤ p b σ)
    (hp1 : ∀ b, ∑ σ, p b σ = 1) {V : ℝ} (mv : Measurable v)
    (hv : ∀ᵐ x ∂μ, |v x| ≤ V) (i : Fin n)
    {f : Ω → (Fin n → X) → ℝ} (mf : ∀ σ, Measurable (f σ))
    {A : ℝ} (hf : ∀ σ x, |f σ x| ≤ A) :
    MemLp (fun z => v (z.2 i) * ∑ σ, p z.1 σ * f σ z.2) 2 (ρ.prod (locations μ n)) := by
  have hmeas : Measurable (fun z : B × (Fin n → X) =>
      v (z.2 i) * ∑ σ, p z.1 σ * f σ z.2) := by
    exact (mv.comp ((measurable_pi_apply i).comp measurable_snd)).mul
      (Finset.measurable_fun_sum _ fun σ _ => ((mp σ).comp measurable_fst).mul
        ((mf σ).comp measurable_snd))
  apply MemLp.of_bound hmeas.aestronglyMeasurable (|V| * |A|)
  have hvi : ∀ᵐ z ∂ρ.prod (locations μ n), |v (z.2 i)| ≤ V :=
    Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae hv)
  filter_upwards [hvi] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul (hz.trans (le_abs_self _)) _ (abs_nonneg _) (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ σ, p z.1 σ * |A| := Finset.sum_le_sum fun σ _ => by
      rw [abs_mul, abs_of_nonneg (hp _ _)]
      exact mul_le_mul_of_nonneg_left ((hf _ _).trans (le_abs_self _)) (hp _ _)
    _ = _ := by rw [← Finset.sum_mul, hp1, one_mul]

variable (S : Signals Ω X)

omit [Fintype Ω] in
theorem measurable_rest (h : ∀ σ, Measurable (S.ξ σ)) (σ : Ω) (I : Finset (Fin n)) :
    Measurable (fun x => S.rest σ x I) := by
  unfold rest
  apply Finset.measurable_fun_prod
  intro i _
  by_cases hi : i ∈ I
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    exact (h σ).comp (measurable_pi_apply i)

omit [Fintype Ω] [MeasurableSpace X] in
theorem abs_rest_le {M : ℝ} (h : ∀ σ x, |S.ξ σ x| ≤ M) (σ : Ω)
    (x : Fin n → X) (I : Finset (Fin n)) :
    |S.rest σ x I| ≤ max 1 M ^ n := by
  rw [rest, Finset.abs_prod]
  calc
    _ ≤ ∏ _i : Fin n, max 1 M :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
        split
        · rw [abs_one]; exact le_max_left _ _
        · exact (h _ _).trans (le_max_right _ _)
    _ = _ := by simp

/-- Fixed-mesh regularity follows from bounded measurable entries.
The three signal bounds and the velocity bound can be unrelated. -/
theorem terms_regular (n : ℕ)
    (mp : ∀ σ, Measurable (fun b => p b σ)) (hp : ∀ b σ, 0 ≤ p b σ)
    (hp1 : ∀ b, ∑ σ, p b σ = 1)
    (mξ : ∀ σ, Measurable (S.ξ σ)) (mδ : ∀ σ, Measurable (S.delta σ))
    (mk : Measurable (Function.uncurry S.pair)) (mv : Measurable v)
    {M D K V : ℝ} (hξ : ∀ σ x, |S.ξ σ x| ≤ M) (hδ : ∀ σ x, |S.delta σ x| ≤ D)
    (hk : ∀ x y, |S.pair x y| ≤ K) (hv : ∀ᵐ x ∂μ, |v x| ≤ V) :
    (S.terms p v n).Regular ρ μ := by
  constructor
  · intro i
    refine weighted_memLp mp hp hp1 mv hv i (f := fun σ x => S.rawD σ x i)
      (fun σ => ((mδ σ).comp (measurable_pi_apply i)).mul (S.measurable_rest mξ σ _))
      (A := |D| * max 1 M ^ n) ?_
    intro σ x
    rw [rawD, abs_mul]
    exact mul_le_mul ((hδ _ _).trans (le_abs_self _)) (S.abs_rest_le hξ σ x _)
      (abs_nonneg _) (abs_nonneg _)
  · intro i j k
    refine weighted_memLp mp hp hp1 mv hv k (f := fun σ x => S.rawK σ x i j)
      (fun σ => (mk.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).mul
        (S.measurable_rest mξ σ _)) (A := |K| * max 1 M ^ n) ?_
    intro σ x
    rw [rawK, abs_mul]
    exact mul_le_mul ((hk _ _).trans (le_abs_self _)) (S.abs_rest_le hξ σ x _)
      (abs_nonneg _) (abs_nonneg _)

/-- Alternative entry point when boundedness comes from finite ranges. -/
theorem terms_regular_of_bounded (n : ℕ)
    (mp : ∀ σ, Measurable (fun b => p b σ)) (hp : ∀ b σ, 0 ≤ p b σ)
    (hp1 : ∀ b, ∑ σ, p b σ = 1)
    (mξ : ∀ σ, Measurable (S.ξ σ)) (mδ : ∀ σ, Measurable (S.delta σ))
    (mk : Measurable (fun z : X × X => S.pair z.1 z.2)) (mv : Measurable v)
    (hξ : ∃ M : ℝ, ∀ σ x, |S.ξ σ x| ≤ M)
    (hδ : ∃ D : ℝ, ∀ σ x, |S.delta σ x| ≤ D)
    (hk : ∃ K : ℝ, ∀ x y, |S.pair x y| ≤ K)
    (hv : ∃ V : ℝ, ∀ x, |v x| ≤ V) :
    (S.terms p v n).Regular ρ μ := by
  obtain ⟨_, hξ⟩ := hξ
  obtain ⟨_, hδ⟩ := hδ
  obtain ⟨_, hk⟩ := hk
  obtain ⟨_, hv⟩ := hv
  exact S.terms_regular n mp hp hp1 mξ mδ mk mv hξ hδ hk (Filter.Eventually.of_forall hv)

end UniqueCFT.Observation.Collision.Signals
end
