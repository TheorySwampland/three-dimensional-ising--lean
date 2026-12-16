module

public import UniqueCFT.Conformal.Pressure.Aligned
public import UniqueCFT.Entropy.Pulse.RampBelow

/-! A common approximation in which both placements see only changes
below their original moving rail. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse.Layer Geometry.Pulse.Layer.Ramp PulseWord.Algebra
open MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : UniqueCFT.Modular.Inclusion.Ground H}
    {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily G.vacuum ι} {s : RailFamily G.vacuum κ}
    {a : Placement r} {b : Placement s} {u t c γ C L M δ : ℝ}
    {f g : ℝ → ℝ} {read : (ℝ → ℝ) → ι × κ}

theorem aligned_alterations_below (v : Vacuum G.vacuum)
    (d : Data L u t c M f) (e : Data L u t c M g)
    (he : ∀ x, x ∉ Ioo u t → f x = g x)
    (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 ≤ C)
    (step : ∀ β, 0 < β → β ≤ δ → ∀ p, p = f ∨ p = g →
      ∀ w z, (Band u t c γ p w ∧ w ≤ p) → (Band u t c γ p z ∧ z ≤ p) → Single L β w z →
        Nonempty (PairedOpening a b (read w) (read z)))
    (sides : ∀ p, p = f ∨ p = g → ∀ w, (Band u t c γ p w ∧ w ≤ p) →
      Nonempty (AlignedPair G a (read p).1 (read w).1 u t γ C p w) ∧
      Nonempty (AlignedPair G b (read p).2 (read w).2 u t γ C p w)) :
    LocalAlterations a b (read f) (read g) := by
  apply LocalAlterations.of_ramps_below v d e he hγ hδ hc step
  intro p hp w hw ε hε ht
  obtain ⟨⟨ha⟩,⟨hb⟩⟩ := sides p hp w hw
  exact ⟨ha.near v hw.1 hε ht,hb.near v hw.1 hε ht⟩

end UniqueCFT.Entropy.Pressure
end
