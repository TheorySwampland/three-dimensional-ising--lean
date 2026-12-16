module

public import UniqueCFT.Entropy.Pulse.Affine

/-!
# Synchronized changes with affine tails

Use the same flat price in both local frames. The finite opening on
the smaller test already controls that price. There is no independent
finiteness hypothesis on either deformed rectangle.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge Filter TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q A B : VonNeumannAlgebra H}

structure AffineTest (Ω : H) (P Q A B : VonNeumannAlgebra H) where
  smaller : VonNeumannAlgebra H
  larger : VonNeumannAlgebra H
  left : smaller ≤ A
  right : A ≤ larger
  apart : Apart Q larger
  flat : Apart Q B
  approx : Approximable B
  down : FromAbove Ω P Q smaller B
  up : FromBelow larger
  lower : ∀ᶠ n in atTop, Nonempty (Bracket Ω P Q (down.test n) B)
  upper : ∀ᶠ n in atTop, Nonempty (Bracket Ω P Q (up.test n) B)

theorem AffineTest.finite (d : AffineTest Ω P Q A B) (v : Vacuum Ω)
    (hpq : P ≤ Q) : chargeAt Ω P Q B ≠ ⊤ :=
  ne_top_of_le_ne_top d.down.finite (chargeAt_le_of_interval v.unit d.down.subset
    le_rfl (d.flat.mono hpq le_rfl) d.flat)

variable [SeparableSpace H]

theorem AffineTest.eq (d : AffineTest Ω P Q A B) (v : Vacuum Ω)
    (hpq : P ≤ Q) : chargeAt Ω P Q A = chargeAt Ω P Q B :=
  chargeAt_affine v hpq d.flat d.approx d.left d.right d.apart d.down d.up d.lower d.upper

variable {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily Ω ι} {s : RailFamily Ω κ}
    {a : Placement r} {b : Placement s} {i j : ι × κ}

theorem Matched.of_affine (v : Vacuum Ω)
    (x : Alteration a i.1 j.1) (y : Alteration b i.2 j.2)
    (u : Motion H) (hu : u Ω = Ω)
    (h₀ : conjugate u (a.segment i.1) = b.segment i.2)
    (h₁ : conjugate u (a.segment j.1) = b.segment j.2)
    (hd : conjugate u x.part.rest = y.part.rest)
    (hx : x.part.Rectangle P Q) (hy : y.part.Rectangle (conjugate u P) (conjugate u Q))
    (e : AffineTest Ω P Q x.part.side B)
    (e' : AffineTest Ω (conjugate u P) (conjugate u Q) y.part.side (conjugate u B)) :
    Matched a b i j :=
  Matched.of_rectangle v x y u hu h₀ h₁ hd hx hy
    (e.finite v hx.subset) (e.eq v hx.subset) (e'.eq v hy.subset)

end UniqueCFT.Entropy.PulseWord.Algebra
end
