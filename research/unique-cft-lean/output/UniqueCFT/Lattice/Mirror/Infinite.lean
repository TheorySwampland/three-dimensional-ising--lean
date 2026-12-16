module

public import UniqueCFT.Lattice.Mirror.Cylinder
public import UniqueCFT.Lattice.Mixing.Double

/-! Infinite-volume relative mixing for arbitrary finite spin readings.
The center, sites and radii are all chosen after the constants. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter MeasureTheory IsingI.BoxHit

/-- One even reading and an arbitrary finite record in the exterior. -/
theorem exists_even_exterior (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ S T : Finset Site, (∀ x ∈ S, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, R ≤ latticeRadius (x - o)) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, F (fun x => !(σ x)) = F σ) →
        |(∫ σ, F σ * H σ ∂ν.val.toMeasure) -
          (∫ σ, F σ ∂ν.val.toMeasure) * (∫ σ, H σ ∂ν.val.toMeasure)| ≤
          C * (density ν R / density ν r) *
            (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |H σ| ∂ν.val.toMeasure) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_even_relative ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro o r R hr hR S T hs ht F H hf hh he
  apply integral_covariance_le_of_eventually ν hf hh
  filter_upwards [eventually_subset_box S] with N hN
  exact h (box N) o r R hr hR _ _ (hf.restrict_inside hs N) (hh.restrict_outside ht N)
    (hf.restrict_even hN he)

/-- Each even terminal in a separate cube contributes its own density ratio. -/
theorem exists_even_boxes (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (o p : Site) (r l R : ℕ), 0 < r → 0 < l →
      b * r ≤ R → b * l ≤ R → 2 * R ≤ latticeRadius (p - o) →
      ∀ S T : Finset Site, (∀ x ∈ S, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, latticeRadius (x - p) ≤ l) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, F (fun x => !(σ x)) = F σ) → (∀ σ, H (fun x => !(σ x)) = H σ) →
        |(∫ σ, F σ * H σ ∂ν.val.toMeasure) -
          (∫ σ, F σ ∂ν.val.toMeasure) * (∫ σ, H σ ∂ν.val.toMeasure)| ≤
          C * (density ν R / density ν r) * (density ν R / density ν l) *
            (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |H σ| ∂ν.val.toMeasure) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_double_even_relative ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro o p r l R hr hl hR hL hsep S T hs ht F H hf hh ef eh
  apply integral_covariance_le_of_eventually ν hf hh
  filter_upwards [eventually_subset_box S, eventually_subset_box T] with N hN hN'
  exact h (box N) o p r l R hr hl hR hL hsep _ _
    (hf.restrict_inside hs N) (hh.restrict_inside ht N) (hf.restrict_even hN ef)
    (hh.restrict_even hN' eh)

end UniqueCFT.Mixing
end
