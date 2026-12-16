module

public import UniqueCFT.Lattice.Mirror.Infinite
public import UniqueCFT.Lattice.Mirror.Center

/-! Mirror-odd relative mixing in the critical state at arbitrary lattice
centers. The inner and outer readings are unrestricted real observables
on their prescribed finite supports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter MeasureTheory IsingI.BoxHit

/-- One mirror-odd reading against an arbitrary exterior reading.
Spin-flip evenness upgrades the square root of the density ratio to
the full density ratio. -/
theorem exists_mirror_exterior (ν : CriticalState) (evenSpin : Bool) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ (i : Fin 3) (S T : Finset Site), (∀ x ∈ S, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, R ≤ latticeRadius (x - o)) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, F (σ ∘ siteReflection o i) = -F σ) →
        (evenSpin = true → ∀ σ, F (fun x => !(σ x)) = F σ) →
        |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤
          C * ((r : ℝ) / R) * Mirror.channelRatio ν evenSpin r R *
            (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |H σ| ∂ν.val.toMeasure) := by
  obtain ⟨b, C, hb, hC, h⟩ := Mirror.exists_relative_bound ν evenSpin
  refine ⟨b, C, hb, hC, ?_⟩
  intro o r R hr hR i S T hs ht F H hf hh ho he
  apply product_bound_of_centered ν o hf hh
  apply integral_product_le_of_eventually ν (hf.centered o) (hh.centered o)
  filter_upwards [eventually_subset_box (Grid.translate (-o) S), h r R hr hR i] with N hn hN
  exact hN _ _ ((hf.centered o).restrict_inside (centered_inside hs) N)
    ((hh.centered o).restrict_outside (centered_outside ht) N)
    (restrict_odd (centered_odd ho) N)
    (fun e => (hf.centered o).restrict_even hn (centered_even o (he e)))

/-- The spin-even, mirror-odd channel for an inner cube and the exterior.
The extra linear power is independent of the frequency of the readings. -/
theorem exists_even_odd_exterior (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ (i : Fin 3) (S T : Finset Site), (∀ x ∈ S, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, R ≤ latticeRadius (x - o)) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, F (σ ∘ siteReflection o i) = -F σ) →
        (∀ σ, F (fun x => !(σ x)) = F σ) →
        |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤
          C * ((r : ℝ) / R) * (density ν R / density ν r) *
            (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |H σ| ∂ν.val.toMeasure) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_mirror_exterior ν true
  exact ⟨b, C, hb, hC, fun o r R hr hR i S T hs ht F H hf hh ho he =>
    h o r R hr hR i S T hs ht F H hf hh ho (fun _ => he)⟩

/-- The mirror crossing at the first end combines with ordinary
even-channel mixing at a second box. The second center need not be
on the reflection plane. -/
theorem exists_even_odd_boxes (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (o p : Site) (r l R : ℕ), 0 < r → 0 < l →
      b * r ≤ R → b * l ≤ R → 2 * R ≤ latticeRadius (p - o) →
      ∀ (i : Fin 3) (S T : Finset Site), (∀ x ∈ S, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, latticeRadius (x - p) ≤ l) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, F (σ ∘ siteReflection o i) = -F σ) →
        (∀ σ, F (fun x => !(σ x)) = F σ) → (∀ σ, H (fun x => !(σ x)) = H σ) →
        |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤
          C * ((r : ℝ) / R) * (density ν R / density ν r) * (density ν R / density ν l) *
            (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |H σ| ∂ν.val.toMeasure) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_double_even_odd_relative ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro o p r l R hr hl hR hL hsep i S T hs ht F H hf hh ho ef eh
  apply product_bound_of_centered ν o hf hh
  apply integral_product_le_of_eventually ν (hf.centered o) (hh.centered o)
  filter_upwards [eventually_subset_box (Grid.translate (-o) S),
    eventually_subset_box (Grid.translate (-o) T),
    h (p - o) r l R hr hl hR hL hsep i] with N hn hm hN
  exact hN _ _ ((hf.centered o).restrict_inside (centered_inside hs) N)
    ((hh.centered o).restrict_inside (centered_second o ht) N)
    (restrict_odd (centered_odd ho) N)
    ((hf.centered o).restrict_even hn (centered_even o ef))
    ((hh.centered o).restrict_even hm (centered_even o eh))

end UniqueCFT.Mixing
end
