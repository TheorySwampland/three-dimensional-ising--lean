module

public import NonzeroQFT.RegularitySeparated

/-! Uniform holomorphic physical charts at every separated configuration. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Metric OsterwalderSchraderAxiom

private def flattenConfig {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ} :
    (Fin n → Fin 3 → 𝕜) →L[𝕜] (Fin n × Fin 3 → 𝕜) :=
  ContinuousLinearMap.pi fun p =>
    (ContinuousLinearMap.proj p.2 : (Fin 3 → 𝕜) →L[𝕜] 𝕜).comp
      (ContinuousLinearMap.proj p.1 : (Fin n → Fin 3 → 𝕜) →L[𝕜] (Fin 3 → 𝕜))

private def unflattenConfig {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ} :
    (Fin n × Fin 3 → 𝕜) →L[𝕜] (Fin n → Fin 3 → 𝕜) :=
  ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (a, j)

private theorem flattenConfig_mem_ball {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}
    {z : Fin n → Fin 3 → 𝕜} {ρ : ℝ} (hz : z ∈ ball 0 ρ) : flattenConfig z ∈ ball 0 ρ := by
  have hnorm : ‖flattenConfig z‖ ≤ ‖z‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun p => ?_
    exact (norm_le_pi_norm (z p.1) p.2).trans (norm_le_pi_norm z p.1)
  exact mem_ball_zero_iff.mpr (hnorm.trans_lt (mem_ball_zero_iff.mp hz))

/-- At every separated configuration, the smeared moments extend holomorphically in
the physical displacements, with one complex ball and bound for all nearby base
configurations and sufficiently small positive mollifier radii. -/
theorem IsProbeTangent.exists_mollifiedMoment_physical_extension_of_injective {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x : Config 2 n} (hx : Function.Injective x) :
    ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ y : Config 2 n, dist y x ≤ η →
      ∀ ε (he : 0 < ε), ε ≤ η → ∃ G : (Fin n → Fin 3 → ℂ) → ℂ,
        AnalyticOnNhd ℂ G (ball 0 ρ) ∧ (∀ z ∈ ball 0 ρ, ‖G z‖ ≤ B) ∧
        ∀ u ∈ ball (0 : Config 2 n) ρ,
          G (complexifyConfig u) = (mollifiedMoment μ (y + u) ε he : ℂ) := by
  by_cases hn : n = 0
  · subst n
    exact ht.exists_mollifiedMoment_physical_extension (fun _ i => Fin.elim0 i)
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have : Nonempty (Fin n × Fin 3) := ⟨(⟨0, hn'⟩, 0)⟩
  obtain ⟨M, hm, _⟩ := ht.exists_separatedJointRepresentation
  obtain ⟨η, hη, ρ, hρ, B, hB, H⟩ :=
    exists_mollifiedMoment_partial_extension_of_disk_directions hm x (unflattenConfig (𝕜 := ℝ))
      (fun p => ht.hasLocalMomentDiskDirection_of_injective hn' x hx _)
  refine ⟨η, hη, ρ, hρ, B, hB, fun y hy ε he hε => ?_⟩
  obtain ⟨G, hG, hbound, htrace⟩ := H y hy ε he hε
  refine ⟨G ∘ flattenConfig,
    fun z hz => (hG _ (flattenConfig_mem_ball hz)).comp (flattenConfig.analyticAt z),
    fun z hz => hbound _ (flattenConfig_mem_ball hz), fun u hu => ?_⟩
  exact htrace (flattenConfig u) (flattenConfig_mem_ball hu)

/-- The unsmeared canonical density has a bounded holomorphic germ in the physical
displacements at every separated configuration. -/
theorem IsProbeTangent.exists_mollifiedDensity_physical_extension_of_injective {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x : Config 2 n} (hx : Function.Injective x) :
    ∃ ρ > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ G : (Fin n → Fin 3 → ℂ) → ℂ,
      AnalyticOnNhd ℂ G (ball 0 ρ) ∧ (∀ z ∈ ball 0 ρ, ‖G z‖ ≤ B) ∧
      ∀ u ∈ ball (0 : Config 2 n) ρ, G (complexifyConfig u) = (mollifiedDensity μ n (x + u) : ℂ) := by
  by_cases hn : n = 0
  · subst n
    let q : ℂ := (mollifiedDensity μ 0 x : ℂ)
    refine ⟨1, zero_lt_one, ‖q‖, norm_nonneg q, fun _ => q, fun _ _ => analyticAt_const,
      fun _ _ => le_rfl, fun u _ => ?_⟩
    exact congrArg (fun y => (mollifiedDensity μ 0 y : ℂ)) (Subsingleton.elim x (x + u))
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have : Nonempty (Fin n × Fin 3) := ⟨(⟨0, hn'⟩, 0)⟩
  let E : (Fin n × Fin 3 → ℝ) →L[ℝ] Config 2 n := unflattenConfig
  obtain ⟨r, hr, C, hC, hcont, hsec⟩ := exists_mollifiedDensity_coordinate_sections x E
    (fun p => ht.hasLocalMomentDiskDirection_of_injective hn' x hx _)
    (isOpen_setOf_injective_config 2 n) hx (ht.continuousOn_mollifiedDensity_of_injective n)
    (fun _ hy => (ht.analyticAt_tendsto_mollifiedDensity_of_injective hy).2)
  obtain ⟨ρ, hρ, B, hB, H⟩ := exists_uniform_analytic_extension_of_bounded_coordinate_sections
    (fun (_ : Unit) u => mollifiedDensity μ n (x + E u)) hr hC (fun _ => hcont) (fun _ => hsec)
  obtain ⟨G, hG, hbound, htrace⟩ := H ()
  refine ⟨ρ, hρ, B, hB, G ∘ flattenConfig,
    fun z hz => (hG _ (flattenConfig_mem_ball hz)).comp (flattenConfig.analyticAt z),
    fun z hz => hbound _ (flattenConfig_mem_ball hz), fun u hu => ?_⟩
  exact htrace (flattenConfig u) (flattenConfig_mem_ball hu)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
