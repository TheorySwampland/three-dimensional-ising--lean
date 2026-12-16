module

public import UniqueCFT.Field.Spectrum.Smear
public import QFTInfra.WightmanAxiom.Spectrum

/-! Smearing translates in one direction becomes multiplication by the
one-dimensional frequency test evaluated on the Euclidean pairing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open MeasureTheory FourierTransform QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Real SchwartzMap FourierTransform InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem fourierInv_shift (g : 𝓢(E, ℂ)) (a p : E) :
    𝓕⁻ (SchwartzMap.compSubConstCLM ℂ a g) p =
      Complex.exp ((2 * π * ⟪a,p⟫_ℝ : ℝ) * Complex.I) * 𝓕⁻ g p := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq', ← integral_const_mul]
  conv_rhs => rw [← integral_sub_right_eq_self _ a (μ := volume)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply, smul_eq_mul, inner_sub_left,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The inverse Fourier transform evaluated at one point, with the
same coordinate convention as the Wightman support axiom. -/
def jointInverse {d n : ℕ} (p : Config d n) : Test d n →L[ℂ] ℂ :=
  let e := fourierCoordinates d n
  let V := EuclideanSpace ℝ (Fin n × Fin (d+1))
  let ev : 𝓢(V, ℂ) →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ (e p)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ)
  ev.comp (((fourierCLE ℂ 𝓢(V, ℂ)).symm : 𝓢(V, ℂ) ≃L[ℂ] 𝓢(V, ℂ)).toContinuousLinearMap.comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm))

variable {d n : ℕ}

theorem jointInverse_apply (p : Config d n) (g : Test d n) :
    jointInverse p g = 𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (fourierCoordinates d n).symm g) (fourierCoordinates d n p) := rfl

theorem jointInverse_shift (p a : Config d n) (g : Test d n) :
    jointInverse p (SchwartzMap.compSubConstCLM ℂ a g) =
      Complex.exp ((2 * π * ⟪fourierCoordinates d n a,
        fourierCoordinates d n p⟫_ℝ : ℝ) * Complex.I) * jointInverse p g := by
  rw [jointInverse_apply, jointInverse_apply, ← fourierInv_shift]
  congr 2

theorem fourierTest_jointInverse (g : Test d n) :
    ∃ v : Test d n, (∀ p, v p = jointInverse p g) ∧ fourierTest v = g := by
  let e := fourierCoordinates d n
  let w := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm g
  let v := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕⁻ w)
  refine ⟨v, fun p => rfl, ?_⟩
  have he : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm v = 𝓕⁻ w := by
    ext x
    simp [v]
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm v)) = g
  rw [he, fourier_fourierInv_eq]
  ext p
  simp [w]

theorem smear_multiplier (a : Config d n) (f : 𝓢(ℝ, ℂ)) (g : Test d n) :
    ∃ v : Test d n, (∀ p, v p = f ⟪fourierCoordinates d n a,
        fourierCoordinates d n p⟫_ℝ * jointInverse p g) ∧
      ∀ w : Test d n →L[ℂ] ℂ,
        w (fourierTest v) =
          ∫ t : ℝ, 𝓕 f t * w (SchwartzMap.compSubConstCLM ℂ (t • a) g) := by
  obtain ⟨u,hu⟩ := exists_smear a (𝓕 f) g
  obtain ⟨v,hv,hvu⟩ := fourierTest_jointInverse u
  refine ⟨v, fun p => ?_, hvu.symm ▸ hu⟩
  let r := ⟪fourierCoordinates d n a, fourierCoordinates d n p⟫_ℝ
  have hr : f r = ∫ t : ℝ, Complex.exp ((2 * π * (t*r) : ℝ) * Complex.I) * 𝓕 f t := by
    conv_lhs => rw [← fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) f, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq']
    simp only [Real.inner_apply, smul_eq_mul]
  rw [hv, hu (jointInverse p), hr, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [jointInverse_shift, map_smul, real_inner_smul_left, r]
  ring

end UniqueCFT.GNS.Spectrum
end
