module

public import UniqueCFT.Entropy.Pulse.RampStack
public import UniqueCFT.Entropy.Pulse.AffineMatch
public import UniqueCFT.Entropy.Pulse.Passage
public import UniqueCFT.Geometry.Pulse.LayerSingle

/-!
# From a single flat interval to arbitrary local changes

Each layer of each stack is subdivided into finitely many changes
supported inside individual flat intervals. These use the same two
geometries. The motion, rectangular test and auxiliary sequences may
be chosen afresh for every interval.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge Geometry.Pulse.Layer Geometry.Pulse.Layer.Ramp MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily Ω ι} {s : RailFamily Ω κ}
    {a : Placement r} {b : Placement s} {i j : ι × κ}

/-- The local geometric data for matching the two openings. -/
structure PairedOpening (a : Placement r) (b : Placement s) (i j : ι × κ) where
  first : Alteration a i.1 j.1
  second : Alteration b i.2 j.2
  motion : Motion H
  fixes : motion Ω = Ω
  initial : conjugate motion (a.segment i.1) = b.segment i.2
  final : conjugate motion (a.segment j.1) = b.segment j.2
  rest : conjugate motion first.part.rest = second.part.rest
  inside : VonNeumannAlgebra H
  whole : VonNeumannAlgebra H
  flat : VonNeumannAlgebra H
  box : first.part.Rectangle inside whole
  image : second.part.Rectangle (conjugate motion inside) (conjugate motion whole)
  left : AffineTest Ω inside whole first.part.side flat
  right : AffineTest Ω (conjugate motion inside) (conjugate motion whole)
    second.part.side (conjugate motion flat)

variable [TopologicalSpace.SeparableSpace H]

theorem PairedOpening.matched (o : PairedOpening a b i j) (v : Vacuum Ω) : Matched a b i j :=
  Matched.of_affine v o.first o.second o.motion o.fixes o.initial o.final o.rest
    o.box o.image o.left o.right

variable {L u t c M γ δ C : ℝ} {f g : ℝ → ℝ} {read : (ℝ → ℝ) → ι × κ}

theorem match_flat_band (v : Vacuum Ω) {β : ℝ} {p w z : ℝ → ℝ}
    (hw : Band u t c γ p w) (hz : Band u t c γ p z) (hr : Raise L β w z)
    (step : ∀ w z, Band u t c γ p w → Band u t c γ p z → Single L β w z →
      Nonempty (PairedOpening a b (read w) (read z))) :
    Relation.EqvGen (Matched a b) (read w) (read z) := by
  refine hr.induction_lip (P := fun y => Relation.EqvGen (Matched a b) (read w) (read y))
    hw.lip hz.lip (.refl _) ?_
  intro w' z' hw' hz' hl hu hsmall hpath
  have h₁ := hw.between hz hw' hl (hsmall.mono.trans hu)
  have h₂ := hw.between hz hz' (hl.trans hsmall.mono) hu
  obtain ⟨o⟩ := step w' z' h₁ h₂ hsmall
  exact .trans _ _ _ hpath (.rel _ _ (o.matched v))

/-- Quantitative control in each placement and single-interval
changes suffice. No limiting duality of a varying segment is assumed. -/
theorem LocalAlterations.of_ramps (v : Vacuum Ω)
    (d : Data L u t c M f) (e : Data L u t c M g)
    (he : ∀ x, x ∉ Ioo u t → f x = g x)
    (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 ≤ C)
    (step : ∀ β, 0 < β → β ≤ δ → ∀ p, p = f ∨ p = g →
      ∀ w z, Band u t c γ p w → Band u t c γ p z → Single L β w z →
        Nonempty (PairedOpening a b (read w) (read z)))
    (near : ∀ p, p = f ∨ p = g → ∀ w, Band u t c γ p w → ∀ ε : ℝ, 0 < ε →
      C * (∫ x, |p x - w x|) < ε →
      a.Near (read p).1 (read w).1 ε ∧ b.Near (read p).2 (read w).2 ε) :
    LocalAlterations a b (read f) (read g) := by
  intro ε hε
  obtain ⟨w,z,hw,hz,hu,ht,hpath⟩ := approximate (R := Matched a b) (read := read)
    d e he hγ hδ hc hε (fun β hβ hβ' p hp _ _ hf hg h =>
      match_flat_band v hf hg h (step β hβ hβ' p hp))
  obtain ⟨h₁,h₂⟩ := near f (.inl rfl) w hw ε hε hu
  obtain ⟨h₃,h₄⟩ := near g (.inr rfl) z hz ε hε ht
  exact ⟨read w,read z,h₁,h₂,h₃,h₄,hpath⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
