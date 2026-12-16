module

public import UniqueCFT.Lattice.TwoPoint.Profile
import IsingI.Moments
import IsingI.Auxiliary

/-! Uniform comparison of the variance unit with the axial covariance.
Every mesh subsequence has a further field limit with strictly positive
two-point profile at one. No uniqueness or scaling law is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)

/-- The variance unit is nonzero and its square is comparable to the
axial correlation, uniformly over all sufficiently small meshes. -/
theorem eventually_axial_comparison_pos (ν : CriticalState) (p : NormalizationTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < normalization ν p a ∧
      axialCorrelation ν ⌊1 / a⌋₊ ≤ C * normalization ν p a ^ 2 ∧
      normalization ν p a ^ 2 ≤ C * axialCorrelation ν ⌊1 / a⌋₊ := by
  by_contra hf
  obtain ⟨ε, _, hp, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let B := fun j : ℕ => (j : ℝ) + 1
  let P := fun (j : ℕ) (a : ℝ) => 0 < normalization ν p a ∧
    axialCorrelation ν ⌊1 / a⌋₊ ≤ B j * normalization ν p a ^ 2 ∧
    normalization ν p a ^ 2 ≤ B j * axialCorrelation ν ⌊1 / a⌋₊
  have hbad (j : ℕ) : ∃ a : ℝ, 0 < a ∧ a < ε j ∧ ¬ P j a := by
    have hn : ∃ᶠ a in 𝓝[>] (0 : ℝ), ¬ P j a :=
      not_eventually.mp fun h => hf ⟨B j, by unfold B; positivity, h⟩
    have hu : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < ε j :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hp j))
    obtain ⟨a, h, ha, he⟩ := (hn.and_eventually (eventually_mem_nhdsWithin.and hu)).exists
    exact ⟨a, ha, he, h⟩
  choose a ha hl hn using hbad
  have hm : IsVanishingMesh a :=
    ⟨ha, squeeze_zero (fun j => (ha j).le) (fun j => (hl j).le) hε⟩
  obtain ⟨k, μ, hk, hμ⟩ := IsingI.exists_weakly_convergent_subsequence ν p a hm
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p _ μ hμ
  have ht := TwoPoint.tendsto_radial (ν := ν) hμ hK zero_lt_one
  have hv := TwoPoint.radial_pos (ν := ν) hμ hK zero_lt_one
  have hb : Tendsto (B ∘ k) atTop atTop :=
    (tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one :
      ∀ j : ℕ, (j : ℝ) ≤ B j) tendsto_natCast_atTop_atTop).comp hk.tendsto_atTop
  have hsm {f : ℕ → ℝ} {L : ℝ} (hl : Tendsto f atTop (𝓝 L)) :
      ∀ᶠ j in atTop, f j < (B ∘ k) j := by
    filter_upwards [hl.eventually_lt_const (lt_add_one L),
      hb.eventually (eventually_ge_atTop (L + 1))] with j hu hv'
    exact hu.trans_le hv'
  suffices h : ∀ᶠ _j : ℕ in atTop, False by exact h.exists.choose_spec
  filter_upwards [IsingI.eventually_normalization_pos ν p hμ.1,
    ht.eventually_const_lt hv, hsm ht,
    hsm (ht.inv₀ hv.ne')] with j hz hq hu hv'
  have hz' := pow_pos hz 2
  have hq' := (lt_div_iff₀ hz').mp hq
  rw [zero_mul] at hq'
  rw [inv_div] at hv'
  exact hn (k j) ⟨hz, (div_le_iff₀ hz').mp hu.le, (div_le_iff₀ hq').mp hv'.le⟩

/-- Uniform two-sided comparison in variance units. -/
theorem eventually_axial_comparison (ν : CriticalState) (p : NormalizationTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      axialCorrelation ν ⌊1 / a⌋₊ ≤ C * normalization ν p a ^ 2 ∧
      normalization ν p a ^ 2 ≤ C * axialCorrelation ν ⌊1 / a⌋₊ := by
  obtain ⟨C, hC, h⟩ := eventually_axial_comparison_pos ν p
  exact ⟨C, hC, h.mono fun _ ha => ha.2⟩

end UniqueCFT
end
