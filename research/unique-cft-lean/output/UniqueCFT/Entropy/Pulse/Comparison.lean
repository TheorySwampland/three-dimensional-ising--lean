module

public import UniqueCFT.Entropy.Pulse.Platform
public import UniqueCFT.Entropy.Pulse.Match

/-!
# A common rectangular charge

A change of either sign is bracketed by removing and adding genuine
openings. The two controls may use unrelated sequences of openings.
The resulting equality also applies to different exterior frames.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q A B : VonNeumannAlgebra H}

/-- The patches may depend on the approximation index. All exterior
algebras remain fixed. No absolute mutual information is used. -/
structure Bracket (Ω : H) (P Q A B : VonNeumannAlgebra H) where
  opposite : VonNeumannAlgebra H
  removedLeft : ℕ → VonNeumannAlgebra H
  removedRight : ℕ → VonNeumannAlgebra H
  addedLeft : ℕ → VonNeumannAlgebra H
  addedRight : ℕ → VonNeumannAlgebra H
  reflected : VonNeumannAlgebra H
  smaller : ∀ᶠ n in atTop, Nonempty (RemovedPair Ω P Q A B opposite
    (removedLeft n) (removedRight n))
  larger : ∀ᶠ n in atTop, AddedPair Ω P Q A B (addedLeft n) (addedRight n) reflected
  lower : Tendsto (fun n => chargeAt Ω opposite (join opposite (removedLeft n))
    (removedRight n)) atTop (𝓝 0)
  upper : Tendsto (fun n => chargeAt Ω (join Q B) (join (join Q B) (addedLeft n))
    (addedRight n)) atTop (𝓝 0)

theorem Bracket.eq (d : Bracket Ω P Q A B) (v : Vacuum Ω)
    (hpq : P ≤ Q) (hb : Apart Q B) : chargeAt Ω P Q A = chargeAt Ω P Q B := by
  apply le_antisymm
  · have h := d.upper.const_add (chargeAt Ω P Q B)
    rw [add_zero] at h
    exact ge_of_tendsto h (d.larger.mono fun _ hn => hn.bound v hpq hb)
  · have h := d.lower.const_add (chargeAt Ω P Q A)
    rw [add_zero] at h
    exact ge_of_tendsto h (d.smaller.mono fun _ hn => hn.some.bound v hpq hb)

variable {w : Wedge (spatialGain Ω)} {o : Opening w}

/-- A charge comparison with a flat test, before any cancellation of
the cost of the local remainder. -/
theorem Opening.Rectangle.of_bracket (h : o.Rectangle P Q) (v : Vacuum Ω)
    (hb : Apart Q B) (d : Bracket Ω P Q o.side B) :
    o.rectangle = chargeAt Ω P Q B :=
  (h.charge v).trans (d.eq v h.subset hb)

variable {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily Ω ι} {s : RailFamily Ω κ}
    {a : Placement r} {b : Placement s} {i j : ι × κ}

/-- Background independence only needs to be checked in each local
coordinate system. A single motion carries the segment, the remainder
and the flat rectangle to their counterparts in the other placement. -/
theorem Matched.of_rectangle (v : Vacuum Ω)
    (x : Alteration a i.1 j.1) (y : Alteration b i.2 j.2)
    (u : Motion H) (hu : u Ω = Ω)
    (h₀ : conjugate u (a.segment i.1) = b.segment i.2)
    (h₁ : conjugate u (a.segment j.1) = b.segment j.2)
    (hd : conjugate u x.part.rest = y.part.rest)
    (hx : x.part.Rectangle P Q) (hy : y.part.Rectangle (conjugate u P) (conjugate u Q))
    (hf : chargeAt Ω P Q B ≠ ⊤)
    (he : chargeAt Ω P Q x.part.side = chargeAt Ω P Q B)
    (he' : chargeAt Ω (conjugate u P) (conjugate u Q) y.part.side =
      chargeAt Ω (conjugate u P) (conjugate u Q) (conjugate u B)) : Matched a b i j := by
  refine Matched.of_motion v x y ?_ ?_ u hu h₀ h₁ hd
  · rwa [hx.charge v, he]
  · rw [hx.charge v, hy.charge v, he, he', chargeAt_fixed u v.unit hu]

theorem Matched.of_brackets (v : Vacuum Ω)
    (x : Alteration a i.1 j.1) (y : Alteration b i.2 j.2)
    (u : Motion H) (hu : u Ω = Ω)
    (h₀ : conjugate u (a.segment i.1) = b.segment i.2)
    (h₁ : conjugate u (a.segment j.1) = b.segment j.2)
    (hd : conjugate u x.part.rest = y.part.rest)
    (hx : x.part.Rectangle P Q) (hy : y.part.Rectangle (conjugate u P) (conjugate u Q))
    (hb : Apart Q B) (hf : chargeAt Ω P Q B ≠ ⊤)
    (e : Bracket Ω P Q x.part.side B)
    (e' : Bracket Ω (conjugate u P) (conjugate u Q) y.part.side (conjugate u B)) :
    Matched a b i j :=
  Matched.of_rectangle v x y u hu h₀ h₁ hd hx hy hf
    (e.eq v hx.subset hb) (e'.eq v hy.subset (hb.conjugate u))

end UniqueCFT.Entropy.PulseWord.Algebra
end
