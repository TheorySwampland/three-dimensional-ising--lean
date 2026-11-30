module

public import NonzeroQFT.InsertionOSSpace
import NonzeroQFT.HankelMirrorVolume
import NonzeroQFT.SpectralPacketOrbit

/-! Covariances of fixed endpoint tests are uniformly bounded under shifts and native reflection. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom

/-- Cauchy–Schwarz for the integral of the product of any two real square-integrable functions. -/
theorem abs_integral_mul_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    |∫ ω, f ω * g ω ∂ρ| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂ρ) * Real.sqrt (∫ ω, g ω ^ 2 ∂ρ) := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) ρ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) ρ := by simpa using hg
  calc
    _ ≤ ∫ ω, |f ω * g ω| ∂ρ := abs_integral_le_integral_abs
    _ = ∫ ω, ‖f ω‖ * ‖g ω‖ ∂ρ := by simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ _ := by
      simpa only [Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'

variable {μ : FieldLaw} {m : FieldMirror}

/-- Translate an endpoint test and reflect it when it belongs to the left word. -/
def endpointTransform (m : FieldMirror) (s : Point 2) (r : Bool) (F : RealTest) : RealTest :=
  if r then m.reflectTest (shiftProbe s F) else shiftProbe s F

theorem hasCompactSupport_endpointTransform (m : FieldMirror) (s : Point 2) (r : Bool)
    {F : RealTest} (hF : HasCompactSupport (F : Point 2 → ℝ)) :
    HasCompactSupport (endpointTransform m s r F : Point 2 → ℝ) := by
  cases r
  · exact hF.comp_homeomorph (Homeomorph.subRight s)
  · exact (hF.comp_homeomorph (Homeomorph.subRight s)).comp_homeomorph m.reflect.toHomeomorph

theorem endpointTransform_abs_le (m : FieldMirror) (s : Point 2) (r : Bool)
    {f F : RealTest} (h : ∀ x, |f x| ≤ F x) (x : Point 2) :
    |endpointTransform m s r f x| ≤ endpointTransform m s r F x := by
  cases r
  · exact h (x - s)
  · exact h (m.reflect x - s)

theorem integral_endpointTransform (m : FieldMirror) (s : Point 2) (r : Bool) (F : RealTest) :
    (∫ x, endpointTransform m s r F x) = ∫ x, F x := by
  cases r
  · exact integral_shiftProbe s F
  · exact (m.integral_reflectTest (shiftProbe s F)).trans (integral_shiftProbe s F)

theorem integral_sq_shiftProbe (hT : TranslationInvariantMoments μ) (s : Point 2) (f : RealTest) :
    (∫ ω, (ω (shiftProbe s f)) ^ 2 ∂μ.toMeasure) = ∫ ω, (ω f) ^ 2 ∂μ.toMeasure := by
  simpa only [mixedMoment, Fin.prod_univ_two, pow_two] using hT 2 (fun _ => f) s

theorem integral_sq_reflectTest (m : FieldMirror)
    (hR : ∀ f : Fin 2 → RealTest, mixedMoment μ (fun i => m.reflectTest (f i)) = mixedMoment μ f)
    (f : RealTest) :
    (∫ ω, (ω (m.reflectTest f)) ^ 2 ∂μ.toMeasure) = ∫ ω, (ω f) ^ 2 ∂μ.toMeasure := by
  simpa only [mixedMoment, Fin.prod_univ_two, pow_two] using hR (fun _ => f)

theorem integral_sq_endpointTransform (hT : TranslationInvariantMoments μ) (m : FieldMirror)
    (hR : ∀ f : Fin 2 → RealTest, mixedMoment μ (fun i => m.reflectTest (f i)) = mixedMoment μ f)
    (s : Point 2) (r : Bool) (F : RealTest) :
    (∫ ω, (ω (endpointTransform m s r F)) ^ 2 ∂μ.toMeasure) =
      ∫ ω, (ω F) ^ 2 ∂μ.toMeasure := by
  cases r <;> simp [endpointTransform, integral_sq_reflectTest m hR, integral_sq_shiftProbe hT]

/-- The second moments of the individual tests bound their mixed second moment. -/
theorem abs_integral_mul_le_sqrt_eval_sq (D : Datum μ m) (f g : RealTest) :
    |∫ ω, ω f * ω g ∂μ.toMeasure| ≤
      Real.sqrt (∫ ω, (ω f) ^ 2 ∂μ.toMeasure) * Real.sqrt (∫ ω, (ω g) ^ 2 ∂μ.toMeasure) := by
  have hLp (F : RealTest) : MemLp (fun ω : TemperedField => ω F) 2 μ.toMeasure :=
    (memLp_two_iff_integrable_sq (continuous_eval_const F).aestronglyMeasurable).mpr (by
      simpa only [Fin.prod_univ_two, pow_two] using D.integrable 2 (fun _ => F))
  exact abs_integral_mul_le_sqrt_integral_sq (hLp f) (hLp g)

/-- Uniform covariance bound for two endpoint tests, independently shifted and optionally reflected. -/
theorem abs_integral_endpoint_mul_le (D : Datum μ m)
    (hR : ∀ f : Fin 2 → RealTest, mixedMoment μ (fun i => m.reflectTest (f i)) = mixedMoment μ f)
    (leftReflect rightReflect : Bool) (s t : Point 2) (F G : RealTest) :
    |∫ ω, ω (endpointTransform m s leftReflect F) * ω (endpointTransform m t rightReflect G) ∂μ.toMeasure| ≤
      Real.sqrt (∫ ω, (ω F) ^ 2 ∂μ.toMeasure) * Real.sqrt (∫ ω, (ω G) ^ 2 ∂μ.toMeasure) := by
  simpa only [integral_sq_endpointTransform D.stationary m hR] using
    abs_integral_mul_le_sqrt_eval_sq D (endpointTransform m s leftReflect F) (endpointTransform m t rightReflect G)

/-- The uniform endpoint bound holds for each native mirror of a critical mixed-moment tangent. -/
theorem tangent_abs_integral_endpoint_mul_le (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror)
    (leftReflect rightReflect : Bool) (s t : Point 2) (F G : RealTest) :
    |∫ ω, ω (endpointTransform m s leftReflect F) * ω (endpointTransform m t rightReflect G) ∂μ.toMeasure| ≤
      Real.sqrt (∫ ω, (ω F) ^ 2 ∂μ.toMeasure) * Real.sqrt (∫ ω, (ω G) ^ 2 ∂μ.toMeasure) :=
  abs_integral_endpoint_mul_le (datum_of_tangent ν p ha hw hm m)
    (m.tangent_mixedMoment_reflect ν.property ha.1 hm) leftReflect rightReflect s t F G

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
