module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Compactness of joint packet measures with a fixed momentum marginal. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology ENNReal

/-- A sequence of joint measures with compact first coordinate and fixed second marginal
has a weakly convergent subsequence, and its limit has the same second marginal. -/
theorem exists_tendsto_subseq_of_fixed_snd
    {U P : Type*} [MetricSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U]
    [MetricSpace P] [CompleteSpace P] [SecondCountableTopology P] [Nonempty P]
    [MeasurableSpace P] [BorelSpace P]
    (ν : ℕ → FiniteMeasure (U × P)) (ξ : FiniteMeasure P)
    (hν : ∀ n, (ν n).map Prod.snd = ξ) :
    ∃ (s : ℕ → ℕ) (ρ : FiniteMeasure (U × P)),
      StrictMono s ∧ Tendsto (ν ∘ s) atTop (𝓝 ρ) ∧ ρ.map Prod.snd = ξ := by
  have hmass (n : ℕ) : (ν n).mass = ξ.mass := by
    simp only [← hν n, FiniteMeasure.mass,
      FiniteMeasure.map_apply _ measurable_snd MeasurableSet.univ, preimage_univ]
  by_cases hξ : ξ.mass = 0
  · have hzero (n : ℕ) : ν n = 0 := (FiniteMeasure.mass_zero_iff _).mp ((hmass n).trans hξ)
    refine ⟨id, 0, strictMono_id, ?_, (hzero 0) ▸ hν 0⟩
    change Tendsto ν atTop (𝓝 0)
    rw [show ν = fun _ => 0 from funext hzero]
    exact tendsto_const_nhds
  let σ (n : ℕ) : ProbabilityMeasure (U × P) := (ν n).normalize
  let η : Measure P := ξ.mass⁻¹ • (ξ : Measure P)
  have hσ (n : ℕ) : (σ n : Measure (U × P)).map Prod.snd = η := by
    have hne : ν n ≠ 0 := (FiniteMeasure.mass_ne_zero_iff _).mp ((hmass n) ▸ hξ)
    change ((ν n).normalize : Measure (U × P)).map Prod.snd = η
    rw [(ν n).toMeasure_normalize_eq_of_ne_zero hne, hmass,
      Measure.map_smul _ measurable_snd.aemeasurable]
    rw [← FiniteMeasure.toMeasure_map, hν]
  have : IsFiniteMeasure η := by dsimp [η]; infer_instance
  have htight : IsTightMeasureSet { (σ n : Measure (U × P)) | n : ℕ } := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hη⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := η)) ε hε
    refine ⟨univ ×ˢ K, isCompact_univ.prod hK, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hset : (univ ×ˢ K)ᶜ = (Prod.snd : U × P → P) ⁻¹' Kᶜ := by ext; simp
    rw [hset, ← Measure.map_apply measurable_snd hK.isClosed.measurableSet.compl, hσ]
    exact hη η (mem_singleton η)
  have hc : IsCompact (closure (range σ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext μ
    constructor
    · rintro ⟨ρ, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨σ n, mem_range_self n, rfl⟩
  obtain ⟨ρ, _, s, hs, hρ⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let μ := ξ.mass • ρ.toFiniteMeasure
  have hlim : Tendsto (ν ∘ s) atTop (𝓝 μ) := by
    have hrescale (n : ℕ) : ν n = ξ.mass • (σ n).toFiniteMeasure := by
      rw [← hmass n]
      exact (ν n).self_eq_mass_smul_normalize
    rw [FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto]
    intro f
    simpa only [Function.comp_apply, hrescale, μ, FiniteMeasure.smul_testAgainstNN_apply,
      smul_eq_mul] using
      ((ProbabilityMeasure.continuous_testAgainstNN_eval f).tendsto ρ |>.comp hρ).const_mul ξ.mass
  refine ⟨s, μ, hs, hlim, ?_⟩
  have hmap := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_snd
  simp only [Function.comp_apply, hν] at hmap
  exact tendsto_nhds_unique hmap tendsto_const_nhds

/-- The product carrier of the discretized energy and transverse momentum. -/
abbrev PacketPowerMomentum := Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 2)

private def packetPowerFourierTest (t : ℝ) (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin 2)) :
    PacketPowerMomentum →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => (((z.1 : ℝ) ^ t : ℝ) : ℂ) * Complex.exp (Complex.I * (inner ℝ z.2 y : ℝ)))
    ((Complex.continuous_ofReal.comp ((Real.continuous_rpow_const ht).comp
      (continuous_subtypeVal.comp continuous_fst))).mul (by fun_prop)) 1 (by
      intro z
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg z.1.property.1 t)]
      exact Real.rpow_le_one z.1.property.1 z.1.property.2 ht)

/-- The mixed power and Fourier transform of a joint packet measure. -/
def packetPowerFourier (ρ : FiniteMeasure PacketPowerMomentum)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ z : PacketPowerMomentum,
    (((z.1 : ℝ) ^ t : ℝ) : ℂ) * Complex.exp (Complex.I * (inner ℝ z.2 y : ℝ)) ∂ρ.toMeasure

/-- Weak convergence preserves each mixed power and Fourier test. -/
theorem tendsto_packetPowerFourier {ι : Type*} {l : Filter ι}
    {ν : ι → FiniteMeasure PacketPowerMomentum} {ρ : FiniteMeasure PacketPowerMomentum}
    (hν : Tendsto ν l (𝓝 ρ)) (t : ℝ) (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n => packetPowerFourier (ν n) t y) l (𝓝 (packetPowerFourier ρ t y)) :=
  (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hν
    (packetPowerFourierTest t ht y)

/-- The pointwise limiting mixed transform of finite approximants with fixed momentum
marginal has a joint finite measure representation. -/
theorem exists_joint_packet_measure
    (ν : ℕ → FiniteMeasure PacketPowerMomentum) (ξ : FiniteMeasure (EuclideanSpace ℝ (Fin 2)))
    (hν : ∀ n, (ν n).map Prod.snd = ξ) (F : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : ∀ t, 0 ≤ t → ∀ y, Tendsto (fun n => packetPowerFourier (ν n) t y) atTop (𝓝 (F t y))) :
    ∃ ρ : FiniteMeasure PacketPowerMomentum, ρ.map Prod.snd = ξ ∧
      ∀ t, 0 ≤ t → ∀ y, packetPowerFourier ρ t y = F t y := by
  obtain ⟨s, ρ, hs, hρ, hm⟩ := exists_tendsto_subseq_of_fixed_snd ν ξ hν
  exact ⟨ρ, hm, fun t ht y => tendsto_nhds_unique (tendsto_packetPowerFourier hρ t ht y)
    ((hF t ht y).comp hs.tendsto_atTop)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
