module

public import NonzeroQFT.SelectionBound
public import NonzeroQFT.SelectionScale
public import NonzeroQFT.SelectionVariance

/-! Select a positive reflected pairing before extracting the compact field subsequence. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped BigOperators Topology

/-- A single compact positive-time test has a uniformly positive reflected second moment
at every sufficiently large record scale, in the units of the fixed probe. -/
theorem exists_reflected_probe_lower_bound (ν : CriticalState) (s : SelectionInput ν) :
    ∃ (f : RealTest) (ε : ℝ), HasCompactSupport (f : Point 2 → ℝ) ∧
      tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧ 0 < ε ∧
      ∀ N : ℕ, 16 ≤ N → IsMagnetizationAtMesh (N : ℝ)⁻¹ →
        boxSusceptibility ν (N / 2) / boxSusceptibility ν N ≤ 1 / 2 →
        ε ≤ ∫ ω : TemperedField, ω (reflectTest f) * ω f
          ∂(probeFieldLaw ν selectionProbe (N : ℝ)⁻¹).toMeasure := by
  obtain ⟨f, c, hfc, hft, hc, hraw⟩ := exists_reflected_plateau_lower_bound ν s
  refine ⟨f, c / 27, hfc, hft, by positivity, ?_⟩
  intro N hN hm hratio
  obtain ⟨hz, hvar⟩ := ν.selectionProbe_variance N (by omega) hm
  rw [probeFieldLaw_product_integral ν _ hm, ← div_eq_inv_mul]
  apply (le_div_iff₀ (sq_pos_of_pos hz)).mpr
  calc
    _ ≤ (c / 27) * (27 * ((N : ℝ)⁻¹)^3 * boxSusceptibility ν N) :=
      mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = c * ((N : ℝ)⁻¹)^3 * boxSusceptibility ν N := by ring
    _ ≤ _ := hraw N hN hm hratio

/-- Choose susceptibility records, extract a convergent subsequence of those records,
then pass the lower bound for one fixed reflected test along that same subsequence. -/
theorem exists_positive_probe_tangent_record (ν : CriticalState) (s : SelectionInput ν)
    (hmesh : ∀ N : ℕ, 0 < N → IsMagnetizationAtMesh (N : ℝ)⁻¹)
    (compactness : ∀ N : ℕ → ℕ, StrictMono N → (∀ j, 0 < N j) →
      ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧
        IsProbeTangent ν selectionProbe (fun j => (N (k j) : ℝ)⁻¹) μ)
    (moments : ∀ (N : ℕ → ℕ) (μ : FieldLaw), StrictMono N → (∀ j, 0 < N j) →
      IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ →
        ProbeMomentsConverge ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), StrictMono N ∧ (∀ j, 0 < N j) ∧
      IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ ∧
      ProbeMomentsConverge ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ ∧
      HasPositiveReflectedPairing μ ∧
      ∀ j m : ℕ, 0 < m → m ≤ N j →
        boxSusceptibility ν m / boxSusceptibility ν (N j) ≤ (m : ℝ) / (N j : ℝ) := by
  obtain ⟨f, ε, hfc, hft, hε, htest⟩ := exists_reflected_probe_lower_bound ν s
  obtain ⟨N, hmono, htwo, htop, hrecord⟩ :=
    NonzeroQFT.exists_susceptibility_record_scale _ s.susceptibility_pos s.growth
  have hratio (j : ℕ) := NonzeroQFT.half_susceptibility_ratio_of_record
    (boxSusceptibility ν) (N j) (htwo j) (hrecord j)
  have hn (j : ℕ) : 0 < N j := lt_of_lt_of_le (by decide : 0 < 2) (htwo j)
  obtain ⟨k, μ, hk, ht⟩ := compactness N hmono hn
  have hNk : StrictMono (N ∘ k) := hmono.comp hk
  have hp (j : ℕ) : 0 < (N ∘ k) j := hn (k j)
  have hm := moments (N ∘ k) μ hNk hp ht
  refine ⟨N ∘ k, μ, hNk, hp, ht, hm, ⟨f, hfc, hft, hε.trans_le ?_⟩,
    fun j => hrecord (k j)⟩
  have hlim : Tendsto (fun j => ∫ ω : TemperedField, ω (reflectTest f) * ω f
      ∂(probeFieldLaw ν selectionProbe (N (k j) : ℝ)⁻¹).toMeasure) atTop
      (𝓝 (∫ ω : TemperedField, ω (reflectTest f) * ω f ∂μ.toMeasure)) := by
    simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Function.comp_apply] using (hm 2 ![reflectTest f, f]).2.2
  apply ge_of_tendsto hlim
  filter_upwards [(htop.comp hk.tendsto_atTop).eventually_ge_atTop 16] with j hj
  exact htest _ hj (hmesh _ (hp j)) (hratio (k j))

/-- The record subsequence yields a tangent with a strictly positive reflected pairing. -/
theorem exists_positive_probe_tangent (ν : CriticalState) (s : SelectionInput ν)
    (hmesh : ∀ N : ℕ, 0 < N → IsMagnetizationAtMesh (N : ℝ)⁻¹)
    (compactness : ∀ N : ℕ → ℕ, StrictMono N → (∀ j, 0 < N j) →
      ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧
        IsProbeTangent ν selectionProbe (fun j => (N (k j) : ℝ)⁻¹) μ)
    (moments : ∀ (N : ℕ → ℕ) (μ : FieldLaw), StrictMono N → (∀ j, 0 < N j) →
      IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ →
        ProbeMomentsConverge ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), StrictMono N ∧ (∀ j, 0 < N j) ∧
      IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ ∧
      ProbeMomentsConverge ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ ∧
      HasPositiveReflectedPairing μ := by
  obtain ⟨N, μ, hN, hp, ht, hm, hpair, _⟩ :=
    exists_positive_probe_tangent_record ν s hmesh compactness moments
  exact ⟨N, μ, hN, hp, ht, hm, hpair⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
