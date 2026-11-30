module

public import NonzeroQFT.TranslationEnergy
public import NonzeroQFT.SpectralJumpPacketCone

/-! Coordinate cone support for the translation coefficient of a finite polynomial. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory NonzeroQFT OsterwalderSchraderAxiom
open scoped NNReal

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

/-- A finite polynomial on a positive coordinate half-space has a joint energy and
momentum law supported in the coordinate spectral cone. -/
theorem exists_coordinate_polynomial_translation_energy_measure_cone
    (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (j : Fin 3) (P : Word (coordinateFieldMirror j) →₀ ℂ) :
    ∃ ρ : FiniteMeasure (ℝ × P₂), ρ.toMeasure.support ⊆ coordinateSpectralCone ∧
      ∀ (t : ℝ≥0) (y : P₂),
        gram (kernel μ (coordinateFieldMirror j)) P
          (action (translationWord (coordinate_packetNormal j) (coordinatePacketTransverse j)
            (coordinatePacketTransverse_reflect j) t y) P) = packetEnergyFourier ρ t y := by
  obtain ⟨ρ, hρ, h⟩ := exists_coordinate_halfSpace_joint_packet_measure_cone ν p ha hw hm j
    (polynomialSupportCoeff P) (polynomialSupportTest P) (polynomialSupportTest_compact P)
    (polynomialSupportTest_halfSpace P)
  refine ⟨ρ, hρ, fun t y => ?_⟩
  rw [gram_polynomial_translation_eq_pair (fun l f => (hm l f).1)]
  exact (h t t.property y).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
