module

public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Initial
public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Prior
public import UniqueCFT.Entropy.Inner.Rectangle.Opening

/-! Geometry of a cut through finitely many small neighborhoods.
A single exceptional set accounts for the omitted boundary curves.
The conditioning region in each neighborhood is left unspecified so
that the same argument applies before and after reversing a concave
crossing.  The prior P is never treated as a quantum system. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set

def collect (A : ℕ → Set ℂ) (n : ℕ) := ⋃ i < n, A i

structure Gate where
  count : ℕ
  base : ℕ → Set ℂ
  piece : Bool → ℕ → Set ℂ
  hole : Set ℂ
  wing : Bool → Set ℂ
  keep : Bool → Set ℂ
  guard : Bool → Set ℂ
  cut : Bool → Set ℂ
  seam : Set ℂ
  δ : ℝ
  R : ℝ
  positive : 0 < δ
  radius : 0 < R

namespace Gate
variable (g : Gate)

def joint := collect g.base g.count

def ends (i : Bool) := collect (g.piece i) g.count

def group (k : ℕ) := g.piece false k ∪ g.base k ∪ g.piece true k

def before (k : ℕ) :=
  collect (g.piece false) k ∪ collect g.base k ∪ collect (g.piece true) k

def apart (A B : Set ℂ) : Prop :=
  ∀ x ∈ A, x ∉ g.seam → ‖x‖ ≤ g.R ∧ ∀ y ∈ B, y ∉ g.seam → g.δ ≤ dist x y

def separated (A B : Set ℂ) : Prop := g.apart A B ∨ g.apart B A

def restore (i : Bool) := g.keep i ∪ g.guard i

/-- Only the local regions used at the end of the cuts have to be
separated from the prior. The guards may touch their own wings. -/
structure Cuts (P : Set ℂ) : Prop where
  disjoint : Disjoint (g.wing false) (g.wing true)
  central : ∀ i, Disjoint (g.wing i) g.joint
  exterior : ∀ i, g.guard i ⊆ (g.wing false ∪ g.wing true ∪ g.joint)ᶜ
  guards : Disjoint (g.guard false) (g.guard true)
  cut_inside : ∀ i, g.cut i ⊆ g.keep i
  keep_inside : ∀ i, g.keep i ⊆ g.wing i
  guard_free : ∀ i, g.separated (g.guard i) (g.wing (!i) ∪ g.joint)
  cut_free : ∀ i, g.separated (g.cut i) (g.guard i ∪ g.wing i)ᶜ
  far_free : ∀ i, g.separated (g.wing i \ g.keep i)
    ((g.keep i \ g.cut i) ∪ g.wing (!i) ∪ g.joint)
  prior_free : g.separated P (g.restore false ∪ g.joint ∪ g.restore true)
  central_free : Disjoint P g.joint
  pieces : ∀ i, g.restore i ⊆ g.ends i ∪ g.seam
  ends : Disjoint (g.ends false) (g.ends true)
  groups : ∀ k < g.count, g.separated (g.group k) (g.before k)

/-- Opening a channel deep inside the conditioning region.  The
remaining condition is redistributed between the two wings. -/
structure Opens (P B U V : Set ℂ) : Prop where
  prior : Disjoint P (U ∪ B ∪ V)
  left : Disjoint U B
  right : Disjoint V B
  hole : g.hole ⊆ B
  /-- The common record has already been removed from the ambient sample. -/
  deep : g.separated g.hole (P ∪ (U ∪ B))ᶜ
  inlet : U ⊆ g.wing false ∪ g.seam
  outlet : V ⊆ g.wing true ∪ g.seam
  middle : g.joint ⊆ (B \ g.hole) ∪ g.seam
  remainder : B \ g.hole ⊆ (g.wing false ∪ g.wing true ∪ g.joint) ∪ g.seam

end Gate
end UniqueCFT.Entropy.Sweep.Curve
end
