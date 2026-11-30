module

public import NonzeroQFT.SpectralPacketGram
public import NonzeroQFT.HankelHalfPlane

/-! Energy measures for arbitrary finite complex superpositions of translated spatial packets. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom
open scoped NNReal

/-- Composition of translated smearings adds their offsets. -/
theorem shiftProbe_shiftProbe (u w : Point 2) (f : RealTest) :
    shiftProbe u (shiftProbe w f) = shiftProbe (u + w) f := by
  apply SchwartzMap.ext
  intro x
  simp only [shiftProbe_apply, sub_sub]

/-- Every finite transverse wave packet has a positive energy law. This retains
arbitrary phases in the coefficients and every relative spatial translation.
The sum on the right involves the reflected orbit on its left side. -/
theorem exists_spatial_polynomialPacket_energy (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : IsForwardNormal m v)
    {ι : Type*} [Fintype ι] {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (d : ι → ℂ)
    (F : ι → (i : Fin k) → Fin (n i) → RealTest) (u : ι → Point 2)
    (hF : ∀ r i j x, m.level x ≤ 0 → shiftProbe (u r) (F r i j) x = 0) :
    ∃ ρ : FiniteMeasure ℝ≥0, ∀ t : ℝ, 0 ≤ t →
      (∑ r, ∑ s, star (d r) * d s *
        mirrorPolynomialPair μ c (fun i j => shiftProbe (t • v + u s - m.reflect (u r)) (F s i j))
          (fun i j => m.reflectTest (F r i j))) =
      ((∫ E : ℝ≥0, Real.exp (-t * E) ∂ρ.toMeasure : ℝ) : ℂ) := by
  let e := (Fintype.equivFin (ι × Fin k)).symm
  let f (r : ι) (i : Fin k) (j : Fin (n i)) := shiftProbe (u r) (F r i j)
  let c' := fun j => d (e j).1 * c (e j).2
  let f' := fun j => f (e j).1 (e j).2
  obtain ⟨ρ, _, hρ, _⟩ := exists_holomorphic_polynomialPacket ν p ha hw hm m hv c' f'
    (fun j l x hx => hF (e j).1 (e j).2 l x hx)
  refine ⟨ρ, fun t ht => ?_⟩
  have hT := translationInvariantMoments_of_tangent ν p ha hw hm
  have hI (l : ℕ) (g : Fin l → RealTest) := (hm l g).1
  rw [← hρ t ht]
  unfold translatedPolynomialKernel
  rw [show c' = (fun j => d (e j).1 * c (e j).2) from rfl]
  have heq := mirrorPolynomialPair_combine μ hI c d
    (fun r i j => shiftProbe (t • v) (f r i j)) (fun r i j => m.reflectTest (f r i j)) e
  rw [heq]
  simp only [f, shiftProbe_shiftProbe, mirrorPolynomialPair_reflect_offsets m hT hI]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
