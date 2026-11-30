module

public import NonzeroQFT.HankelTangent
public import NonzeroQFT.HankelNormal
public import NonzeroQFT.HankelContinuity
public import NonzeroQFT.HankelLaplace

/-! A positive energy measure and bounded holomorphic continuation for reflected
polynomial autocorrelations along a native normal of a critical Ising tangent. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom Set
open scoped NNReal

/-- A single positive finite energy measure represents a reflected polynomial packet at
all nonnegative real times. Its holomorphic continuation is bounded by its zero-time
value throughout the open right half-plane. -/
theorem exists_holomorphic_polynomialPacket (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : IsForwardNormal m v)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j x, m.level x ≤ 0 → f i j x = 0) :
    let K := translatedPolynomialKernel μ m v c f
    ∃ (ρ : FiniteMeasure ℝ≥0) (G : ℂ → ℂ),
      (∀ t : ℝ, 0 ≤ t → K t = ((∫ E : ℝ≥0, Real.exp (-t * E) ∂ρ.toMeasure : ℝ) : ℂ)) ∧
      DifferentiableOn ℂ G {z : ℂ | 0 < z.re} ∧
      (∀ t : ℝ, 0 ≤ t → G t = K t) ∧
      ∀ z : ℂ, 0 < z.re → ‖G z‖ ≤ (K z.re).re ∧ (K z.re).re ≤ (K 0).re := by
  let K := translatedPolynomialKernel μ m v c f
  obtain ⟨him, hgrid⟩ := exists_polynomialPacket_spectrum ν p ha hw hm m hv c f hf
  have hcont : Continuous (fun t => (K t).re) :=
    Complex.continuous_re.comp (continuous_translatedPolynomialKernel_of_tangent ha hw hm m v c f)
  have hmesh (b : ℕ) (hb : 0 < b) := hgrid (b : ℝ)⁻¹ (by positivity)
  obtain ⟨ρ, G, hρ, hG, hreal, hbound⟩ := NonzeroQFT.exists_laplaceExtension_of_meshMoments
    hcont.continuousOn (fun b hb => by simpa only [div_eq_mul_inv] using hmesh b hb)
  have hcast (t : ℝ) (ht : 0 ≤ t) : ((K t).re : ℂ) = K t := by
    apply Complex.ext
    · rfl
    · exact (him t ht).symm
  exact ⟨ρ, G, fun t ht => (hcast t ht).symm.trans (congrArg Complex.ofReal (hρ t ht).symm),
    hG, fun t ht => (hreal t ht).trans (hcast t ht), hbound⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
