module

public import OSReconstruction.vNA.Unbounded.StoneTheorem
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Bounded operators obtained by integrating a strongly continuous
unitary group against Schwartz functions in the time variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open MeasureTheory FourierTransform
open scoped FourierTransform InnerProductSpace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (U : OneParameterUnitaryGroup E)

theorem inner_group (t : ℝ) (x y : E) : ⟪U.U t x, U.U t y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
    U.unitary_left, one_apply_eq_self]

theorem norm_group (t : ℝ) (x : E) : ‖U.U t x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_group, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

theorem integrable_group (f : 𝓢(ℝ, ℂ)) (x : E) :
    Integrable (fun t : ℝ => f t • U.U t x) := by
  have hc : Continuous (fun t : ℝ => f t • U.U t x) := f.continuous.smul (U.continuous x)
  rw [← integrable_norm_iff hc.aestronglyMeasurable]
  simp only [norm_smul, norm_group]
  exact f.integrable.norm.mul_const _

/-- The integrated group representation with the physical time convention. -/
def timeIntegral (f : 𝓢(ℝ, ℂ)) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ t : ℝ, f t • U.U t x
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_group U f x) (integrable_group U f y)
      map_smul' := fun c x => by
        simp only [map_smul, smul_comm (f _ ) c, integral_smul, RingHom.id_apply] }
    (∫ t : ℝ, ‖f t‖) (fun x => by
      change ‖∫ t : ℝ, f t • U.U t x‖ ≤ _
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [norm_smul, norm_group, integral_mul_const])

theorem timeIntegral_apply (f : 𝓢(ℝ, ℂ)) (x : E) :
    timeIntegral U f x = ∫ t : ℝ, f t • U.U t x := rfl

/-- A packet in the frequency variable. -/
def packet : 𝓢(ℝ, ℂ) →ₗ[ℂ] E →L[ℂ] E where
  toFun f := timeIntegral U (𝓕 f)
  map_add' f g := by
    ext x
    simp only [FourierTransform.fourier_add, timeIntegral_apply, add_apply, add_smul]
    exact integral_add (integrable_group U (𝓕 f) x) (integrable_group U (𝓕 g) x)
  map_smul' c f := by
    ext x
    simp only [FourierTransform.fourier_smul, timeIntegral_apply, smul_apply, smul_eq_mul,
      mul_smul, integral_smul, RingHom.id_apply]

theorem packet_apply (f : 𝓢(ℝ, ℂ)) (x : E) :
    packet U f x = ∫ t : ℝ, 𝓕 f t • U.U t x := rfl

theorem inner_packet (f : 𝓢(ℝ, ℂ)) (x y : E) :
    ⟪x, packet U f y⟫_ℂ = ∫ t : ℝ, 𝓕 f t * ⟪x, U.U t y⟫_ℂ := by
  rw [packet_apply, ← integral_inner (integrable_group U _ _)]
  simp only [inner_smul_right]

/-- Distributional spectrum in the nonnegative half-line. -/
def PositiveSpectrum : Prop :=
  ∀ f : 𝓢(ℝ, ℂ), (∀ p : ℝ, 0 ≤ p → f p = 0) → packet U f = 0

end UniqueCFT.GNS.Spectrum
end
