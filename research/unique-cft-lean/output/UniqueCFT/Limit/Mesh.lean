module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel
public import UniqueCFT.Limit.DilationMesh
import UniqueCFT.Limit.Transport
import IsingI.LawUnique
import IsingI.Dilation
import IsingI.Moments
import NonGaussianQFT.ProbeRescaling

/-! Stability of scaling limits when the relative change in the lattice
spacing tends to zero. Both sides of the change may use arbitrary real
meshes, and the reference test can be chosen freely. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (tendsto_fieldLaw_smul)

/-- Nonnegative multipliers relating weakly convergent laws must tend to
one if both limiting variances at one test are one.
Compactify the multipliers by c ↦ 1 / (1 + c) before passing to a limit. -/
theorem tendsto_multiplier_of_normalized_rescalings {P Q : ℕ → FieldLaw}
    {μ η : FieldLaw} {p : NormalizationTest} {c : ℕ → ℝ}
    (hP : Tendsto P atTop (𝓝 μ)) (hQ : Tendsto Q atTop (𝓝 η))
    (hμ : IsVarianceNormalized p μ) (hη : IsVarianceNormalized p η)
    (hc : ∀ j, 0 ≤ c j)
    (he : ∀ᶠ j in atTop, Q j = (P j).map (fun ω => c j • ω)) : Tendsto c atTop (𝓝 1) := by
  let d (j : ℕ) := (1 + c j)⁻¹
  have hd (j : ℕ) : d j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (by linarith [hc j]), inv_le_one_of_one_le₀ (by linarith [hc j])⟩
  apply tendsto_of_subseq_tendsto
  intro l hl
  obtain ⟨t, _, m, hmono, ht⟩ := isCompact_Icc.tendsto_subseq (x := d ∘ l) (fun _ => hd _)
  let k := l ∘ m
  have hk : Tendsto k atTop atTop := hl.comp hmono.tendsto_atTop
  change Tendsto (d ∘ k) atTop (𝓝 t) at ht
  have ht' : Tendsto (fun i => 1 - d (k i)) atTop (𝓝 (1 - t)) := ht.const_sub _
  have heq : μ.map (fun ω => (1 - t) • ω) = η.map (fun ω => t • ω) := by
    apply IsingI.law_limit_unique (tendsto_fieldLaw_smul (hP.comp hk) ht')
    refine (tendsto_fieldLaw_smul (hQ.comp hk) ht).congr' ?_
    filter_upwards [hk.eventually he] with j hj
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Function.comp_apply, hj, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
    have hdj : d (k j) * c (k j) = 1 - d (k j) := by
      have hp : 0 < 1 + c (k j) := by linarith [hc (k j)]
      unfold d
      field_simp
      ring
    simp only [Function.comp_def, smul_smul, hdj]
  have hm := congrArg (fun ρ : FieldLaw => mixedMoment ρ (fun _ : Fin 2 => p.test)) heq
  simp only [mixedMoment_rescale] at hm
  simp only [mixedMoment, Fin.prod_const, hμ.2.2, hη.2.2, mul_one] at hm
  have ht₁ : 1 - t = t := by nlinarith
  have ht₀ : t ≠ 0 := by linarith
  have ht₂ : t⁻¹ - 1 = 1 := by
    field_simp
    linarith
  have hv := (ht.inv₀ ht₀).sub_const 1
  rw [ht₂] at hv
  refine ⟨m, ?_⟩
  simpa only [Function.comp_def, k, d, inv_inv, add_sub_cancel_left] using hv

/-- Two sequences of laws related by nonnegative scalar multipliers must
have the same limit if both limiting variances at one test are one. -/
theorem law_eq_of_normalized_rescalings {P Q : ℕ → FieldLaw}
    {μ η : FieldLaw} {p : NormalizationTest} {c : ℕ → ℝ}
    (hP : Tendsto P atTop (𝓝 μ)) (hQ : Tendsto Q atTop (𝓝 η))
    (hμ : IsVarianceNormalized p μ) (hη : IsVarianceNormalized p η)
    (hc : ∀ j, 0 ≤ c j)
    (he : ∀ᶠ j in atTop, Q j = (P j).map (fun ω => c j • ω)) : μ = η := by
  have ht := tendsto_multiplier_of_normalized_rescalings hP hQ hμ hη hc he
  have heq := IsingI.law_limit_unique hQ ((tendsto_fieldLaw_smul hP ht).congr' (he.mono fun _ h => h.symm))
  rw [heq]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, one_smul]
  exact Measure.map_id.symm

variable {ν : CriticalState} {p : NormalizationTest} {a r : ℕ → ℝ} {μ η : FieldLaw}

/-- A vanishing mesh remains one under positive convergent multipliers. -/
theorem mesh_mul {s : ℝ} (ha : IsVanishingMesh a) (hr : ∀ j, 0 < r j)
    (h : Tendsto r atTop (𝓝 s)) : IsVanishingMesh (fun j => r j * a j) :=
  ⟨fun j => mul_pos (hr j) (ha.1 j), by simpa using h.mul ha.2⟩

/-- Reindex a weak limit by any cofinal map of sequences. -/
theorem reindex_limit (ht : IsSubsequentialScalingLimit ν p a μ)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    IsSubsequentialScalingLimit ν p (a ∘ k) μ :=
  ⟨⟨fun j => ht.1.1 (k j), ht.1.2.comp hk⟩, ht.2.comp hk⟩

private theorem nearby_above (ht : IsSubsequentialScalingLimit ν p a μ)
    (hle : ∀ j, 1 ≤ r j) (h : Tendsto r atTop (𝓝 1))
    (hu : IsSubsequentialScalingLimit ν p (fun j => r j * a j) η) :
    η = μ ∧ Tendsto (fun j => normalization ν p (r j * a j) / normalization ν p (a j))
      atTop (𝓝 1) := by
  have hr (j : ℕ) : 0 < r j := zero_lt_one.trans_le (hle j)
  have ht' := tendsto_fieldLaw_comp ht.2 (IsingI.tendsto_dilateTest hr hle h)
  have hid : μ.map (fun ω => ω.comp (ContinuousLinearMap.id ℝ RealTest)) = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_id
  rw [hid] at ht'
  let c (j : ℕ) := normalization ν p (r j * a j) / normalization ν p (a j) / r j ^ 3
  have hc (j : ℕ) : 0 ≤ c j :=
    div_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg (hr j).le _)
  have hη := (IsingI.mixed_moments_converge ν p _ η hu).2
  have hμ := (IsingI.mixed_moments_converge ν p _ μ ht).2
  have he : ∀ᶠ j in atTop,
      (normalizedFieldLaw ν p (a j)).map (fun ω => ω.comp (dilateTest (r j) (hr j))) =
        (normalizedFieldLaw ν p (r j * a j)).map (fun ω => c j • ω) := by
    filter_upwards [IsingI.eventually_normalization_pos ν p hu.1] with j hj
    exact normalizedFieldLaw_dilate ν p (ht.1.1 j) (hr j) hj
  refine ⟨law_eq_of_normalized_rescalings hu.2 ht' hη hμ hc he, ?_⟩
  have htend := (tendsto_multiplier_of_normalized_rescalings hu.2 ht' hη hμ hc he).mul (h.pow 3)
  rw [one_pow, one_mul] at htend
  exact htend.congr fun j => div_mul_cancel₀ _ (pow_ne_zero _ (hr j).ne')

/-- Two converging sequences of normalized fields have identical laws when
the ratio of their meshes tends to one, from either side. -/
theorem nearby_limit_eq (ht : IsSubsequentialScalingLimit ν p a μ)
    (hr : ∀ j, 0 < r j) (h : Tendsto r atTop (𝓝 1))
    (hu : IsSubsequentialScalingLimit ν p (fun j => r j * a j) η) : η = μ := by
  have hor : ∃ᶠ j in atTop, 1 ≤ r j ∨ r j ≤ 1 :=
    (Eventually.of_forall fun j => le_total _ _).frequently
  rcases frequently_or_distrib.mp hor with hge | hle
  · obtain ⟨k, hk, hkr⟩ := exists_seq_forall_of_frequently hge
    exact (nearby_above (r := r ∘ k) (reindex_limit ht hk) hkr (h.comp hk) (reindex_limit hu hk)).1
  · obtain ⟨k, hk, hkr⟩ := exists_seq_forall_of_frequently hle
    let s (j : ℕ) := (r (k j))⁻¹
    have hs (j : ℕ) : 1 ≤ s j := (one_le_inv₀ (hr _)).mpr (hkr j)
    have hs' : Tendsto s atTop (𝓝 1) := by
      simpa only [s, Function.comp_def, inv_one] using (h.comp hk).inv₀ one_ne_zero
    apply Eq.symm
    refine (nearby_above (reindex_limit hu hk) hs hs' ?_).1
    simpa only [s, Function.comp_def, inv_mul_cancel_left₀ (hr _).ne'] using
      (reindex_limit ht hk)

/-- Arbitrary positive perturbations of a vanishing real mesh preserve the
full prescribed subsequential limit when their relative size tends to zero. -/
theorem transport_nearby (ht : IsSubsequentialScalingLimit ν p a μ)
    (hr : ∀ j, 0 < r j) (h : Tendsto r atTop (𝓝 1)) :
    IsSubsequentialScalingLimit ν p (fun j => r j * a j) μ := by
  have hb := mesh_mul ht.1 hr h
  refine ⟨hb, tendsto_of_subseq_tendsto fun k hk => ?_⟩
  obtain ⟨l, η, hl, hη⟩ := IsingI.exists_weakly_convergent_subsequence ν p
    (fun j => r (k j) * a (k j)) ⟨fun j => hb.1 _, hb.2.comp hk⟩
  have hkl := hk.comp hl.tendsto_atTop
  obtain rfl := nearby_limit_eq (reindex_limit ht hkl) (r := r ∘ (k ∘ l))
    (fun j => hr _) (h.comp hkl) hη
  exact ⟨l, hη.2⟩

/-- The variance normalizations of nearby real meshes have ratio tending
to one, with no one-sided condition on the relative perturbation. -/
theorem nearby_ratio_limit (ht : IsSubsequentialScalingLimit ν p a μ)
    (hr : ∀ j, 0 < r j) (h : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun j => normalization ν p (r j * a j) / normalization ν p (a j))
      atTop (𝓝 1) := by
  let m (j : ℕ) := max 1 (r j)
  let s (j : ℕ) := m j / r j
  have hma (j) : 1 ≤ m j := le_max_left _ _
  have hm : Tendsto m atTop (𝓝 1) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (1 : ℝ))).max h
  have hsa (j) : 1 ≤ s j := (one_le_div (hr j)).mpr (le_max_right _ _)
  have hs : Tendsto s atTop (𝓝 1) := by
    simpa only [div_one] using! hm.div h one_ne_zero
  have ht' := transport_nearby ht hr h
  have htm := transport_nearby ht (fun j => zero_lt_one.trans_le (hma j)) hm
  have hts := transport_nearby ht' (fun j => zero_lt_one.trans_le (hsa j)) hs
  have hm' := (nearby_above ht hma hm htm).2
  have hs' := (nearby_above ht' hsa hs hts).2
  have hu := hm'.div hs' one_ne_zero
  rw [div_one] at hu
  refine hu.congr' ?_
  filter_upwards [IsingI.eventually_normalization_pos ν p htm.1] with j hj
  simp only [Pi.div_apply]
  rw [show s j * (r j * a j) = m j * a j by
    rw [← mul_assoc, show s j * r j = m j from div_mul_cancel₀ _ (hr j).ne']]
  exact div_div_div_cancel_left₀ _ _ hj.ne'

end UniqueCFT
end
