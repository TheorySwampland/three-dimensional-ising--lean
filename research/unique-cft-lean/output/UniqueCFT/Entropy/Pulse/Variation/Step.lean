module

public import UniqueCFT.Entropy.Pulse.Variation.Family
public import UniqueCFT.Entropy.Pulse.Variation.Middle
public import UniqueCFT.Entropy.Pulse.RampChain

/-! Geometric statements used in comparing two actual placements of
the same altered segment. The endpoint estimates use the full segment.
An elementary lift is confined to a single flat interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Layer PulseWord PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R h τ k : ℝ}
    {u : Frames N Ω h τ k} {c : DiskSeam u R} {V : RailMotion N Ω R} {s : Speed R h τ k}
    {l p q r l' r' : Path}

def Segments (d : Rejoins c V s) (D : RailSchedule N Ω R) (v : Vacuum Ω) : Prop :=
  ∀ {l p q r : Path} (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q),
    (placement d he hw D v).segment j =
      conjugate (V.op * u.op l) (N.alg (middlePiece R h τ k p j.val).body)

/-- A fixed compact horizontal interval, a lower bound and the old
profile delimit all approximations. They do not depend on their mesh.
The other rail and both exterior arms stay fixed. -/
structure Inside (j : Index s p q) (i : Bool) (a b t : ℝ) (m : Index s p q) : Prop where
  le : m ≤ j
  fixed : m.val (!i) = j.val (!i)
  outside : ∀ x, x ∉ Icc a b → m.val i x = j.val i x
  floor : ∀ x ∈ Icc a b, t ≤ m.val i x

def Openings (d : Rejoins c V s) (D : RailSchedule N Ω R) (v : Vacuum Ω) : Prop :=
  ∀ {l p q r l' r' : Path} (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (hw' : Path.Straight (l'++p++r'))
    (j : Index s p q) (i : Bool) (a b t : ℝ), a ≤ b →
    Icc a b ⊆ Ioo 0 (offset R h τ k p i) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 < β → β ≤ δ → ∀ m n : Index s p q,
      Inside j i a b t m → Inside j i a b t n →
      Single (offset R h τ k p i) β (m.val i) (n.val i) →
      Matched (placement d he hw D v) (placement d he hw' D v) (m,m) (n,n)

end UniqueCFT.Entropy.Pulse.Variation
end
