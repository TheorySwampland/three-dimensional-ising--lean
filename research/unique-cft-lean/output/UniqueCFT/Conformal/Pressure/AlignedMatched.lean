module

public import UniqueCFT.Conformal.Pressure.AlignedBelow

/-! Matched charges in the two actual placements suffice for the
finite ramp chain. Each elementary rectangle may first be evaluated
in its own coordinates, even when the change of coordinates reverses
time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse.Layer Geometry.Pulse.Layer.Ramp PulseWord.Algebra
open MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : UniqueCFT.Modular.Inclusion.Ground H}
    {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily G.vacuum ι} {s : RailFamily G.vacuum κ}
    {a : Placement r} {b : Placement s} {u t c γ C L M δ : ℝ}
    {f g : ℝ → ℝ} {read : (ℝ → ℝ) → ι × κ}

theorem aligned_alterations_below_matched (v : Vacuum G.vacuum)
    (d : Data L u t c M f) (e : Data L u t c M g)
    (he : ∀ x, x ∉ Ioo u t → f x = g x)
    (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 ≤ C)
    (step : ∀ β, 0 < β → β ≤ δ → ∀ p, p = f ∨ p = g →
      ∀ w z, (Band u t c γ p w ∧ w ≤ p) → (Band u t c γ p z ∧ z ≤ p) → Single L β w z →
        Matched a b (read w) (read z))
    (sides : ∀ p, p = f ∨ p = g → ∀ w, (Band u t c γ p w ∧ w ≤ p) →
      Nonempty (AlignedPair G a (read p).1 (read w).1 u t γ C p w) ∧
      Nonempty (AlignedPair G b (read p).2 (read w).2 u t γ C p w)) :
    LocalAlterations a b (read f) (read g) := by
  intro ε hε
  have chain (β : ℝ) (hβ : 0 < β) (hβ' : β ≤ δ) (p : ℝ → ℝ) (hp : p = f ∨ p = g)
      (w z : ℝ → ℝ) (hw : Band u t c γ p w ∧ w ≤ p) (hz : Band u t c γ p z ∧ z ≤ p)
      (hr : Raise L β w z) : Relation.EqvGen (Matched a b) (read w) (read z) := by
    refine hr.induction_lip (P := fun y => Relation.EqvGen (Matched a b) (read w) (read y))
      hw.1.lip hz.1.lip (.refl _) ?_
    intro w' z' hw' hz' hl hu hsmall hpath
    have h₁ := hw.1.between hz.1 hw' hl (hsmall.mono.trans hu)
    have h₂ := hw.1.between hz.1 hz' (hl.trans hsmall.mono) hu
    have h₃ := hu.trans hz.2
    exact .trans _ _ _ hpath (.rel _ _ (step β hβ hβ' p hp w' z'
      ⟨h₁,hsmall.mono.trans h₃⟩ ⟨h₂,h₃⟩ hsmall))
  obtain ⟨w,z,hw,hz,hu,ht,hpath⟩ := approximate_below (R := Matched a b) (read := read)
    d e he hγ hδ hc hε chain
  obtain ⟨⟨af⟩,⟨bf⟩⟩ := sides f (.inl rfl) w hw
  obtain ⟨⟨ag⟩,⟨bg⟩⟩ := sides g (.inr rfl) z hz
  exact ⟨read w,read z,af.near v hw.1 hε hu,bf.near v hw.1 hε hu,
    ag.near v hz.1 hε ht,bg.near v hz.1 hε ht,hpath⟩

end UniqueCFT.Entropy.Pressure
end
