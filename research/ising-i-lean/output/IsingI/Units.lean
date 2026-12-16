module

public import IsingI.Moments
import NonzeroQFT.Hermite
import NonGaussianQFT.ProbeTransfer
import PositiveFourth.UnitMoment

/-! A weakly convergent sequence in arbitrary positive field units has a
canonical change to variance units whenever the limiting law is nonzero.
The scalar is determined by a single real marginal. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (hermiteBasis hermiteExpansion
  tendsto_fieldLaw_smul integral_pow_fieldLaw_smul mixedMoment_fieldLaw_smul
  integrable_prod_fieldLaw_smul)

section Marginal

variable {X : ℕ → FieldLaw} {μ η : FieldLaw}

/-- Weak limits agree on each real marginal. -/
private theorem marginal_unique (hμ : Tendsto X atTop (𝓝 μ)) (hη : Tendsto X atTop (𝓝 η))
    (f : RealTest) :
    μ.toMeasure.map (fun ω : TemperedField => ω f) =
      η.toMeasure.map (fun ω : TemperedField => ω f) := by
  have hf : Continuous (fun ω : TemperedField => ω f) := continuous_eval_const f
  have h := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous X μ hμ hf)
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous X η hη hf)
  simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure h

private theorem second_unique (hμ : Tendsto X atTop (𝓝 μ)) (hη : Tendsto X atTop (𝓝 η))
    (f : RealTest) :
    (∫ ω : TemperedField, (ω f)^2 ∂μ.toMeasure) =
      ∫ ω : TemperedField, (ω f)^2 ∂η.toMeasure := by
  have hf : Continuous (fun ω : TemperedField => ω f) := continuous_eval_const f
  have hs : Continuous (fun t : ℝ => t^2) := continuous_id.pow 2
  have h := congrArg (fun ρ : Measure ℝ => ∫ t, t^2 ∂ρ) (marginal_unique hμ hη f)
  simpa only [integral_map hf.measurable.aemeasurable hs.measurable.aestronglyMeasurable] using h

/-- On a common set of full measure all the Hermite coefficients vanish.
Continuity then forces the distribution itself to vanish. -/
private theorem zero_of_zero_limit (hμ : Tendsto X atTop (𝓝 μ))
    (hη : Tendsto X atTop (𝓝 (η.map (fun ω => (0 : ℝ) • ω)))) :
    μ.toMeasure = Measure.dirac (0 : TemperedField) := by
  have hcoeff : ∀ᵐ ω : TemperedField ∂μ.toMeasure, ∀ n, ω (hermiteBasis n) = 0 := by
    refine ae_all_iff.mpr fun n => ?_
    have hc : Continuous (fun ω : TemperedField => ω (hermiteBasis n)) :=
      continuous_eval_const _
    apply ae_of_ae_map (p := fun t : ℝ => t = 0) hc.measurable.aemeasurable
    rw [marginal_unique hμ hη (hermiteBasis n), ProbabilityMeasure.toMeasure_map]
    simp [Measure.map_const, ae_dirac_eq]
  have hzero : (id : TemperedField → TemperedField) =ᵐ[μ.toMeasure] fun _ => 0 := by
    filter_upwards [hcoeff] with ω hω
    apply ContinuousLinearMap.ext
    intro f
    change ω f = 0
    apply ((hermiteExpansion f).mapL ω).unique
    exact hasSum_zero.congr_fun fun n => by rw [map_smul, hω, smul_zero]
  simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul] using
    Measure.map_congr hzero

end Marginal

private theorem undo_smul (η : FieldLaw) {c : ℝ} (hc : 0 < c) :
    (η.map (fun ω => c • ω)).map (fun ω => c⁻¹ • ω) = η := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  simp only [Function.comp_def, inv_smul_smul₀ hc.ne']
  exact Measure.map_id

/-- The inverse multiplier recovers the variance-normalized law on the tail. -/
private theorem undo_smul_eventually {X Y : ℕ → FieldLaw} {r : ℕ → ℝ}
    (h : ∀ᶠ j in atTop, 0 < r j ∧ X j = (Y j).map (fun ω => r j • ω)) :
    (fun j => (X j).map (fun ω => (r j)⁻¹ • ω)) =ᶠ[atTop] Y := by
  filter_upwards [h] with j hj
  rw [hj.2, undo_smul _ hj.1]

/-- Compactness of a real interval suffices for the multipliers. If the
multipliers escape to infinity, applying their reciprocals forces the unit
variance marginal to vanish. Every finite cluster value is the same standard
deviation, and is nonzero by the Hermite expansion. -/
private theorem scalar_subsequence {X Y : ℕ → FieldLaw} {μ η : FieldLaw}
    {p : NormalizationTest} {r : ℕ → ℝ}
    (hX : Tendsto X atTop (𝓝 μ)) (hY : Tendsto Y atTop (𝓝 η))
    (hn : IsNonzeroLaw μ) (hv : IsVarianceNormalized p η)
    (h : ∀ᶠ j in atTop, 0 < r j ∧ X j = (Y j).map (fun ω => r j • ω)) :
    0 < Real.sqrt (∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure) ∧
    ∃ k : ℕ → ℕ, Tendsto (r ∘ k) atTop
      (𝓝 (Real.sqrt (∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure))) := by
  have hb : ¬Tendsto r atTop atTop := by
    intro hr
    have hzero := (tendsto_fieldLaw_smul hX hr.inv_tendsto_atTop).congr' (undo_smul_eventually h)
    have he := second_unique hY hzero p.test
    rw [hv.2.2, integral_pow_fieldLaw_smul] at he
    norm_num at he
  rw [tendsto_atTop] at hb
  obtain ⟨B, hB⟩ := not_forall.mp hb
  have hcompact : ∃ᶠ j in atTop, r j ∈ Set.Icc 0 B :=
    ((not_eventually.mp hB).and_eventually h).mono
      fun _ hj => ⟨hj.2.1.le, (lt_of_not_ge hj.1).le⟩
  obtain ⟨c, hc, k, hk, hr⟩ := isCompact_Icc.tendsto_subseq' hcompact
  have hx := hX.comp hk.tendsto_atTop
  have hy : Tendsto (X ∘ k) atTop (𝓝 (η.map (fun ω => c • ω))) := by
    refine (tendsto_fieldLaw_smul (hY.comp hk.tendsto_atTop) hr).congr' ?_
    filter_upwards [hk.tendsto_atTop.eventually h] with j hj using hj.2.symm
  have hcpos : 0 < c := by
    refine lt_of_le_of_ne hc.1 fun he => ?_
    subst c
    exact hn (zero_of_zero_limit hx hy)
  have he := second_unique hx hy p.test
  rw [integral_pow_fieldLaw_smul, hv.2.2, mul_one] at he
  rw [he, Real.sqrt_sq hcpos.le]
  exact ⟨hcpos, k, hr⟩

variable {ν : CriticalState} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor} {μ : FieldLaw}

/-- Equality at the lattice level before taking any limits. -/
private theorem field_scale (ha : IsVanishingMesh a) (hw : IsWeakFieldLimit ν atTop a z μ)
    (p : NormalizationTest) :
    ∀ᶠ j in atTop, 0 < (z (a j) : ℝ) * normalization ν p (a j) ∧
      rescaledFieldLaw ν (a j) (z (a j)) = (normalizedFieldLaw ν p (a j)).map
        (fun ω => ((z (a j) : ℝ) * normalization ν p (a j)) • ω) := by
  filter_upwards [hw.1, eventually_normalization_pos ν p ha] with j hmag hp
  refine ⟨mul_pos (z (a j)).2 hp, ?_⟩
  have hmeas : Measurable (normalizedMagnetization ν p (a j)) :=
    (continuous_const_smul _).measurable.comp hmag.2
  apply ProbabilityMeasure.toMeasure_injective
  simp only [rescaledFieldLaw, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable hmeas]
  simp only [Function.comp_def, normalizedMagnetization, smul_smul, mul_inv_cancel_right₀ hp.ne']

/-- For every reference test the ratio of the two field multipliers tends
to the strictly positive standard deviation of that test in the limiting law. -/
theorem weak_limit_scale (ha : IsVanishingMesh a) (hw : IsWeakFieldLimit ν atTop a z μ)
    (hn : IsNonzeroLaw μ) (p : NormalizationTest) :
    0 < Real.sqrt (∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure) ∧
    Tendsto (fun j => (z (a j) : ℝ) * normalization ν p (a j)) atTop
      (𝓝 (Real.sqrt (∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure))) := by
  let r (j : ℕ) := (z (a j) : ℝ) * normalization ν p (a j)
  let c := Real.sqrt (∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure)
  have hsub (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
      0 < c ∧ ∃ m : ℕ → ℕ, Tendsto (fun j => r (k (m j))) atTop (𝓝 c) := by
    have hak : IsVanishingMesh (a ∘ k) := ⟨fun j => ha.1 (k j), ha.2.comp hk⟩
    obtain ⟨l, η, hl, hη⟩ := exists_weakly_convergent_subsequence ν p (a ∘ k) hak
    have hv := (mixed_moments_converge ν p _ η hη).2
    have hkl := hk.comp hl.tendsto_atTop
    obtain ⟨hc, i, hi⟩ := scalar_subsequence (r := r ∘ (k ∘ l))
      (hw.2.comp hkl) hη.2 hn hv (hkl.eventually (field_scale ha hw p))
    exact ⟨hc, l ∘ i, hi⟩
  exact ⟨(hsub id tendsto_id).1, tendsto_of_subseq_tendsto fun k hk => (hsub k hk).2⟩

/-- Weak convergence to a nonzero law implies convergence of every mixed
moment, and gives a variance-normalized limit along the original sequence
for any prescribed reference test. -/
theorem reduce_units_for (ha : IsVanishingMesh a) (hw : IsWeakFieldLimit ν atTop a z μ)
    (hn : IsNonzeroLaw μ) (p : NormalizationTest) :
    IsFieldLimit ν atTop a z μ ∧ ∃ (η : FieldLaw) (c : ℝ), 0 < c ∧
      IsSubsequentialScalingLimit ν p a η ∧ μ = η.map (fun ω => c • ω) := by
  let r (j : ℕ) := (z (a j) : ℝ) * normalization ν p (a j)
  let c := Real.sqrt (∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure)
  let η := μ.map (fun ω => c⁻¹ • ω)
  obtain ⟨hc, hr⟩ : 0 < c ∧ Tendsto r atTop (𝓝 c) := weak_limit_scale ha hw hn p
  have he := field_scale ha hw p
  have ht : IsSubsequentialScalingLimit ν p a η :=
    ⟨ha, (tendsto_fieldLaw_smul hw.2 (hr.inv₀ hc.ne')).congr' (undo_smul_eventually he)⟩
  have heq : μ = η.map (fun ω => c • ω) := by
    simpa only [η, inv_inv] using (undo_smul μ (inv_pos.mpr hc)).symm
  refine ⟨⟨hw, ?_⟩, η, c, hc, ht, heq⟩
  intro n f
  obtain ⟨hi, hj, hm⟩ := (mixed_moments_converge ν p a η ht).1 n f
  have heval (ρ : FieldLaw) (t : ℝ) :
      mixedMoment (ρ.map (fun ω => t • ω)) f = t ^ n * mixedMoment ρ f :=
    mixedMoment_fieldLaw_smul ρ t f
  rw [heq, heval]
  refine ⟨integrable_prod_fieldLaw_smul c hi, ?_, ((hr.pow n).mul hm).congr' ?_⟩
  · filter_upwards [he] with j h
    rw [h.2]
    exact integrable_prod_fieldLaw_smul (r j) (hj j)
  · filter_upwards [he] with j h
    rw [h.2, heval]

/-- In the selection-test units every nonzero weak field limit is a
positive multiple of a variance-normalized scaling limit on the same mesh. -/
theorem reduce_units (ha : IsVanishingMesh a) (hw : IsWeakFieldLimit ν atTop a z μ)
    (hn : IsNonzeroLaw μ) :
    IsFieldLimit ν atTop a z μ ∧ ∃ (η : FieldLaw) (c : ℝ), 0 < c ∧
      IsSubsequentialScalingLimit ν selectionTest a η ∧ μ = η.map (fun ω => c • ω) :=
  reduce_units_for ha hw hn selectionTest

end IsingI
end
