module

public import UniqueCFT.Conformal.Magnetic.Law
import UniqueCFT.Field.AnalyticGeometry
import UniqueCFT.Field.Analytic
import UniqueCFT.Field.Parity
import UniqueCFT.Field.MomentDetermination
import NonzeroQFT.AngularVolume
import Mathlib.Analysis.Analytic.Uniqueness

/-! Identification of two critical laws from one germ per positive
even degree. The germs, meshes and normalizing tests may all differ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {ν ν' : CriticalState} {p p' : NormalizationTest} {a a' : ℕ → ℝ}
    {μ μ' : FieldLaw} {K K' : CorrelationKernel} {c : ℝ}

/-- Analytic continuation on the connected configuration space of
distinct points permits a different comparison window at every order. -/
theorem kernel_ratio_of_germ (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (hμ' : IsSubsequentialScalingLimit ν' p' a' μ')
    (hK' : RepresentsSeparatedMoments μ' K')
    (h : ∀ n : ℕ, 0 < n → Even n → ∃ x : Config 2 n, Function.Injective x ∧
      ∀ᶠ y in 𝓝 x, K n y = c^n * K' n y) {n : ℕ} (hn : 0 < n)
    {x : Config 2 n} (hx : Function.Injective x) :
    K n x = c^n * K' n x := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨y,hy,hg⟩ := h n hn he
    have ha := separated_kernel_analytic hμ hK n
    have hb : AnalyticOnNhd ℝ (fun z => c^n * K' n z) {z | Function.Injective z} :=
      fun z hz => analyticAt_const.mul (separated_kernel_analytic hμ' hK' n z hz)
    exact ha.eqOn_of_preconnected_of_eventuallyEq hb
      (isPreconnected_distinct_config n) hy hg hx
  · rw [(spin_flip_of_scaling_limit hμ).odd_kernel hK ho hx,
      (spin_flip_of_scaling_limit hμ').odd_kernel hK' ho hx,mul_zero]

/-- If all positive even kernel germs agree up to a single change of
field units, the change of units identifies the full probability laws. -/
theorem law_rescale_of_germ (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (hμ' : IsSubsequentialScalingLimit ν' p' a' μ')
    (hK' : RepresentsSeparatedMoments μ' K')
    (h : ∀ n : ℕ, 0 < n → Even n → ∃ x : Config 2 n, Function.Injective x ∧
      ∀ᶠ y in 𝓝 x, K n y = c^n * K' n y) :
    μ = μ'.map (fun ω : TemperedField => c • ω) := by
  apply field_law_ext_of_compact_characteristic
  intro f hf
  have hm (n : ℕ) : (∫ ω : TemperedField, (ω f)^n ∂μ.toMeasure) =
      c^n * ∫ ω : TemperedField, (ω f)^n ∂μ'.toMeasure := by
    by_cases hn : n = 0
    · simp [hn]
    let F : Fin n → RealTest := fun _ => f
    have he : mixedMoment μ F = c^n * mixedMoment μ' F := by
      rw [mixedMoment_eq_kernel hμ hK F (fun _ => hf),
        mixedMoment_eq_kernel hμ' hK' F (fun _ => hf),← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_injective_config n] with x hx
      rw [kernel_ratio_of_germ hμ hK hμ' hK' h (Nat.pos_of_ne_zero hn) hx,mul_left_comm]
    simpa only [F,mixedMoment,Fin.prod_const] using he
  have he : fieldCharacteristic (μ'.map (fun ω : TemperedField => c • ω)) f =
      fieldCharacteristic μ' (c • f) := by
    have hc : Continuous (fun ω : TemperedField => Complex.exp ((ω f : ℂ) * Complex.I)) := by
      fun_prop
    rw [fieldCharacteristic,ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_const_smul _).measurable.aemeasurable
        hc.measurable.aestronglyMeasurable]
    simp only [fieldCharacteristic,map_smul,smul_apply,smul_eq_mul]
  rw [he]
  have hf' : HasCompactSupport ⇑(c • f) := hf.smul_left (f := fun _ => c)
  refine (fieldCharacteristic_hasSum hμ hf).unique
    ((fieldCharacteristic_hasSum hμ' hf').congr_fun ?_)
  intro n
  simp only [hm,map_smul,smul_eq_mul,mul_pow,integral_const_mul]

theorem law_eq_of_germ (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (hμ' : IsSubsequentialScalingLimit ν' p' a' μ')
    (hK' : RepresentsSeparatedMoments μ' K')
    (h : ∀ n : ℕ, 0 < n → Even n → ∃ x : Config 2 n, Function.Injective x ∧
      ∀ᶠ y in 𝓝 x, K n y = K' n y) : μ = μ' := by
  have he := law_rescale_of_germ (c := 1) hμ hK hμ' hK' (by simpa using h)
  apply ProbabilityMeasure.toMeasure_injective
  rw [he,ProbabilityMeasure.toMeasure_map]
  simp only [one_smul]
  exact Measure.map_id

end UniqueCFT.Magnetic
end
