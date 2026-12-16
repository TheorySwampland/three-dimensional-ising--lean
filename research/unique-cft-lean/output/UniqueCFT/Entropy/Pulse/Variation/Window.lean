module

public import UniqueCFT.Entropy.Pulse.Variation.Zoom
public import UniqueCFT.Entropy.Pulse.Variation.Arms
public import UniqueCFT.Entropy.Pulse.Variation.Narrow
public import UniqueCFT.Geometry.Pulse.Short.AffineRemote

/-! Geometry of a marked change in common coordinates. The middle
regions and the change of height do not depend on either exterior.
The two exterior shapes may be different, even at infinity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {p q : Path}

def movingRegion {a L : ℝ} (z : Rails a L) (i : Bool) : Set Point :=
  if i then z.upper else z.lower

def view (p : Path) (m : Shape) (R h τ k : ℝ) (i : Bool) (x c t : ℝ) : Set Point :=
  zoom R i x c t '' (middlePiece R h τ k p m).body

def screen {l r : Path} (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (m : Index s p q) (i : Bool) (x c t : ℝ) : Set Point :=
  lens R h τ k l i x c t ''
    ((movingRegion (pair he hw m).val (!i) ∪ tails (2*R) (duration h (l++p++r))) ∪
      arms R h τ k l p r)

def skyline (s : Speed R h τ k) (l p r : Path) (m : Shape) (i : Bool) (x c t : ℝ) : Profile :=
  focus x c t (backdrop R h τ k l i (displaced s l p r m i))

def rise (m n : Shape) (i : Bool) (x t : ℝ) : Profile := focus x 0 t (n i - m i)

structure Window (w : ℝ) (g f : Profile) (A A' B : Set Point) : Prop where
  remote : AffineRemote (128*w) g
  small : Small w f
  inner : Inner w f
  initial : IsOpen A
  final : IsOpen A'
  test : IsOpen B
  inside : develop (Short.box (128*w)) ⊆ A
  upper : A ⊆ region g
  changed : A' = A ∩ region (g+f)
  fixed : B ⊆ leftover (64*w) g

structure Chart {l r : Path} (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (m n : Index s p q) (i : Bool) (x c w t : ℝ) : Prop where
  positive : 0 < t
  old : lens R h τ k l i x c t '' movingRegion (pair he hw m).val i =
    opposite (skyline s l p r m.val i x c t)
  new : lens R h τ k l i x c t '' movingRegion (pair he hw n).val i =
    opposite (skyline s l p r m.val i x c t + rise m.val n.val i x t)
  window : Window w (skyline s l p r m.val i x c t) (rise m.val n.val i x t)
    (view p m.val R h τ k i x c t) (view p n.val R h τ k i x c t) (screen he hw m i x c t)

end UniqueCFT.Entropy.Pulse.Variation
end
