module

public import StressTensor.Agreement.Outer

/-! Compact local bounds on the nine single-stress components suffice
for arbitrary symmetric windows. They are independent of the test shape. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}

/-- A local bound restricted to one stress and arbitrary magnetic arity.
No control is required on a set meeting a coincidence diagonal. -/
def ComponentBound (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) : Prop :=
  ∀ (m : ℕ) (S : Set (Position m)), IsCompact S →
    (∀ p ∈ S, IsSeparated ![p.1] p.2) → ∀ i j : Fin 3, ∃ C : ℝ,
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ r : Node m, locate a r ∈ S →
      |latticeMoment ν z ℓ a ![r.1] r.2 ![Matrix.single i j 1]| ≤ C

private def weight (H : Point 2 → Tensor) (f : Fin m → RealTest) (i j : Fin 3)
    (p : Position m) : ℝ := H p.1 i j * ∏ k, f k (p.2 k)

private theorem weight_bound (hH : IsTensorTest H) (hf : IsCompactFamily f)
    (i j : Fin 3) : ∃ M : ℝ, ∀ p ∈ window H f, |weight H f i j p| ≤ M := by
  have h : Continuous (weight H f i j) :=
    ((hH.2.2 i j).continuous.comp continuous_fst).mul (continuous_finsetProd _
      fun k _ => (f k).continuous.comp ((continuous_apply k).comp continuous_snd))
  simpa only [Real.norm_eq_abs] using
    (compact_window hH hf).exists_bound_of_continuousOn h.continuousOn

private theorem weighted_table (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) (H : Point 2 → Tensor) (f : Fin m → RealTest) (r : Node m) :
    table ν z ℓ H f a r = ∑ i, ∑ j, weight H f i j (locate a r) *
      latticeMoment ν z ℓ a ![r.1] r.2 ![Matrix.single i j 1] := by
  rw [table, lattice_components, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem step_bound (hb : ComponentBound ν z ℓ) (hH : IsTensorTest H) (hf : IsCompactFamily f)
    (hs : ∀ p ∈ window H f, IsSeparated ![p.1] p.2) :
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p, |step ν z ℓ H f a p| ≤ B := by
  choose C hC using hb m _ (compact_window hH hf) hs
  choose M hM using weight_bound hH hf
  let B := ∑ i, ∑ j, |M i j| * |C i j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨B, ?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hC i)] with a ha p
  by_cases h : locate a (select a p) ∈ window H f
  · rw [step, weighted_table]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [abs_mul]
    exact mul_le_mul ((hM i j _ h).trans (le_abs_self _))
      ((ha i j _ h).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  rwa [step, table_off_window ν z ℓ h, abs_zero]

theorem square_bound (hb : ComponentBound ν z ℓ) (hH : IsTensorTest H) (hf : IsCompactFamily f)
    (hs : ∀ p ∈ window H f, IsSeparated ![p.1] p.2) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), Integrable (fun p => step ν z ℓ H f a p ^ 2) volume ∧
      (∫ p, step ν z ℓ H f a p ^ 2) ≤ C := by
  obtain ⟨B, hB⟩ := step_bound hb hH hf hs
  obtain ⟨S, hS, h⟩ := compact_step ν z ℓ hH hf
  let u := S.indicator (fun _ => B^2)
  have hu : Integrable u volume :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  refine ⟨∫ p, u p, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hB, h] with a ha h1 h2
  have bound (p) : step ν z ℓ H f a p ^ 2 ≤ u p := by
    by_cases hp : p ∈ S
    · rw [show u p = B^2 from Set.indicator_of_mem hp _, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h1 p) _
    simp [u, hp, h2 p hp]
  have hi : Integrable (fun p => step ν z ℓ H f a p ^ 2) volume :=
    hu.mono' (((integral_step ν z ℓ ha hH hf).1.aemeasurable.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact bound p)
  exact ⟨hi, integral_mono hi hu bound⟩

/-- Compact bounds and the nearest-site limits identify the single-stress
functional on all separated product tests, at every magnetic order. -/
theorem agreement_of_bound {T : StressInsertion}
    (hsm : HasSmearedLimit ν z ℓ T) (hsep : HasSeparatedLimit ν z ℓ T.kernel)
    (hb : ComponentBound ν z ℓ) : AgreesAtSeparation T := by
  intro m f hf H hH hs
  have h : ∀ p ∈ window H f, IsSeparated ![p.1] p.2 :=
    fun p hp => hs p.1 hp.1 p.2 hp.2
  obtain ⟨hi, ht⟩ := weighted_limit hsep hH hf (square_bound hb hH hf h)
  exact ⟨hi, tendsto_nhds_unique (hsm m f hf H hH) ht⟩

end StressTensor.Agreement
end
