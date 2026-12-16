module

public import UniqueCFT.Conformal.Magnetic.LawDilation
import UniqueCFT.Field.MomentDetermination
import IsingI.Compose

/-! Homogeneity of the separated kernels identifies the dilation of
the entire critical field law. The characteristic series is used only
for compact tests. Unrestricted Schwartz tests are recovered by density
in the strong dual law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {r Δ : ℝ}

/-- Equality as probability measures on the full strong dual at a
single positive multiplier. Only the inverse multiplier is needed in
the hypothesis on the kernels. -/
theorem law_of_kernel (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hr : 0 < r)
    (h : ∀ n, ∀ x : Config 2 n, Function.Injective x →
      K n (r⁻¹ • x) = (r⁻¹) ^ (-(n:ℝ)*Δ) * K n x) :
    μ.map (fun ω : TemperedField => ω.comp (dilateTest r hr)) =
      μ.map (fun ω : TemperedField => r ^ (Δ - 3) • ω) := by
  apply field_law_ext_of_compact_characteristic
  intro f hf
  let c := r ^ (Δ - 3)
  have hc : Continuous (fun ω : TemperedField => Complex.exp ((ω f : ℂ) * Complex.I)) := by
    fun_prop
  have he : fieldCharacteristic (μ.map (fun ω : TemperedField => ω.comp (dilateTest r hr))) f =
      fieldCharacteristic μ (dilateTest r hr f) := by
    rw [fieldCharacteristic,ProbabilityMeasure.toMeasure_map,
      integral_map (IsingI.continuous_comp_right _).measurable.aemeasurable
        hc.measurable.aestronglyMeasurable]
    rfl
  have hs : fieldCharacteristic (μ.map (fun ω : TemperedField => c • ω)) f =
      fieldCharacteristic μ (c • f) := by
    rw [fieldCharacteristic,ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_const_smul _).measurable.aemeasurable
        hc.measurable.aestronglyMeasurable]
    simp only [fieldCharacteristic,map_smul,smul_apply,smul_eq_mul]
  rw [he,hs]
  have hf' : HasCompactSupport ⇑(c • f) := hf.smul_left (f := fun _ => c)
  refine (fieldCharacteristic_hasSum hμ (compact_dilateTest hr hf)).unique
    ((fieldCharacteristic_hasSum hμ hf').congr_fun ?_)
  intro n
  have hm := compact_moment_dilation hμ hK hr (h n) (fun _ => f) (fun _ => hf)
  simp only [mixedMoment,Fin.prod_const] at hm
  rw [hm]
  simp only [map_smul,smul_eq_mul,mul_pow,integral_const_mul,c]

/-- The same scaling dimension acts on every finite family of real
Schwartz tests without any support separation. -/
theorem scale_of_kernel (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (h : ∀ n (r : ℝ), 0 < r → ∀ x : Config 2 n, Function.Injective x →
      K n (r • x) = r ^ (-(n:ℝ)*Δ) * K n x) :
    IsScaleCovariant μ Δ := by
  intro r hr n f
  let T := fun ω : TemperedField => fun i => ω (f i)
  have ht : Continuous T := continuous_pi fun i => continuous_eval_const (f i)
  have he := congrArg (fun ρ : FieldLaw => ρ.toMeasure.map T)
    (law_of_kernel hμ hK hr (fun k => h k _ (inv_pos.mpr hr)))
  simp only [ProbabilityMeasure.toMeasure_map] at he
  rw [Measure.map_map ht.measurable (IsingI.continuous_comp_right _).measurable,
    Measure.map_map ht.measurable (continuous_const_smul _).measurable] at he
  exact he

end UniqueCFT.Magnetic
end
