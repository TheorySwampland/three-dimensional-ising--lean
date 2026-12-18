module

public import StressTensor.Affine.Amplified.Main
public import StressTensor.Affine.Translation.Block
import UniqueCFT.Observation.MixtureInverse

/-! A common bound for all moments of each fixed order, including inverse
moments. Orthogonal compression cannot increase the amplified second
moment. The conclusion survives isometric re-encoding in another space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Amplified

open MeasureTheory ProbabilityTheory QFTModel.Ising3D UniqueCFT.Observation
open UniqueCFT.Observation.Mixture UniqueCFT.Overlap
open StressTensor.Affine.Translation (block block_adjoint block_idem)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {S : Ω → E} {B : ℝ}

/-- If the mixed overlap with the projection L is exactly its own
self-overlap, the integral of the squared density difference pays for
the discarded modes. The output signal T need only have the Gram of L. -/
theorem second_projected (L : Ω → E) (T : Ω → V)
    (hL : ∀ i j, ⟪L i, S j⟫ = ⟪L i, L j⟫) (hT : ∀ i j, ⟪T i, T j⟫ = ⟪L i, L j⟫)
    (h : RpowBound (stdGaussian E) (density p S) 2 B) :
    RpowBound (stdGaussian V) (density p T) 2 B := by
  have he : overlap p p L S = overlap p p L L := by simp only [overlap, hL]
  have ht : overlap p p T T = overlap p p L L := by simp only [overlap, hT]
  have hpos : 0 ≤ ∫ y, (density p L y - density p S y) ^ 2 ∂stdGaussian E :=
    integral_nonneg fun _ => sq_nonneg _
  rw [integral_density_sub_sq, he] at hpos
  have hh := h.integral_le
  simp only [Real.rpow_two, integral_density_sq] at hh
  constructor
  · simp only [Real.rpow_two]
    exact integrable_density_sq p T
  simp only [Real.rpow_two, integral_density_sq, ht]
  linarith only [hh, hpos]

/-- One amplification simultaneously controls the positive and negative
moments in any finite-dimensional encoding of the projection. -/
theorem projected_moments (L : Ω → E) (T : Ω → V)
    (hL : ∀ i j, ⟪L i, S j⟫ = ⟪L i, L j⟫) (hT : ∀ i j, ⟪T i, T j⟫ = ⟪L i, L j⟫)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) {β : ℝ} (hβ : 1 ≤ β)
    (h : RpowBound (stdGaussian E) (density p (fun i => amplification β • S i)) 2 B) :
    RpowBound (stdGaussian V) (density p T) β B ∧
      RpowBound (stdGaussian V) (density p T) (-β) B := by
  apply rpowBound_of_amplified _ _ hp h1 hβ
  exact second_projected (fun i => amplification β • L i) (fun i => amplification β • T i)
    (fun i j => by rw [real_inner_smul_left, real_inner_smul_right, hL,
      real_inner_smul_left, real_inner_smul_right])
    (fun i j => by rw [real_inner_smul_left, real_inner_smul_right, hT,
      real_inner_smul_left, real_inner_smul_right]) h

theorem exists_density_moments (ν : CriticalState) {d β : ℝ} (hd : 0 < d) (hβ : 1 ≤ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s M : ℝ), 1 ≤ s → 1 ≤ M →
      ∀ (D : Finset Site) (b : Site → ℝ), (D.card : ℝ) ≤ M ^ 3 * s ^ 3 →
        (∀ i ∈ D, b i ^ 2 ≤ d / varianceScale ν s) →
        let P := density (prior ν D) (signal D b)
        RpowBound (stdGaussian (Space D)) P β (Real.exp (K * M ^ 6)) ∧
        RpowBound (stdGaussian (Space D)) P (-β) (Real.exp (K * M ^ 6)) := by
  obtain ⟨K, hK, h⟩ := density_bound ν hd (amplification β)
  exact ⟨K, hK, fun s M hs hM D b hv hw =>
    rpowBound_of_amplified _ _ (prior_nonneg ν D) (prior_total ν D) hβ (h s M hs hM D b hv hw)⟩

universe u

theorem exists_block_moments (ν : CriticalState) {d β : ℝ} (hd : 0 < d) (hβ : 1 ≤ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s M : ℝ), 1 ≤ s → 1 ≤ M →
      ∀ (D : Finset Site) (b : Site → ℝ), (D.card : ℝ) ≤ M ^ 3 * s ^ 3 →
        (∀ i ∈ D, b i ^ 2 ≤ d / varianceScale ν s) →
        ∀ {κ : Type} [DecidableEq κ] (π : ↥D → κ)
          {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
          [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (f : Space D → V),
          (∀ x y, ⟪f x, f y⟫ = ⟪block π x, block π y⟫) →
          let P := density (prior ν D) (f ∘ signal D b)
          RpowBound (stdGaussian V) P β (Real.exp (K * M ^ 6)) ∧
          RpowBound (stdGaussian V) P (-β) (Real.exp (K * M ^ 6)) := by
  obtain ⟨K, hK, h⟩ := density_bound ν hd (amplification β)
  refine ⟨K, hK, ?_⟩
  intro s M hs hM D b hv hw κ _ π V _ _ _ _ _ f hf
  exact projected_moments (block π ∘ signal D b) (f ∘ signal D b)
    (fun i j => by simp only [Function.comp_apply, block_adjoint, block_idem])
    (fun i j => hf _ _) (prior_nonneg ν D) (prior_total ν D) hβ (h s M hs hM D b hv hw)

end StressTensor.Affine.Amplified
end
