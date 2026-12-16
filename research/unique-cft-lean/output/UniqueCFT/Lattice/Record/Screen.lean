module

public import UniqueCFT.Lattice.Record.Amplitude
import UniqueCFT.Lattice.ExternalField.Separator

/-!
# Records on a separating shell

A screen consists of a plane strip and an upper shell, both read as
part of the complete record. The same upper pattern is prescribed on
the reflected lower shell when evaluating the squared amplitude.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Mixing Entropy
open scoped Classical

variable {n : ℕ} {k U V M E : Finset PlaneSite} {Z Y : Finset ↥(box n)}

theorem Layout.swap (L : Layout n k U V M) : Layout n k V U M :=
  ⟨L.pins, L.right, L.left, L.disjoint.symm, by rw [Finset.union_comm V U, L.middle]⟩

def restrictPattern {A : Type*} {S T : Finset A} (h : S ⊆ T) (x : Pattern T) : Pattern S :=
  fun i => x ⟨i.val, h i.prop⟩

/-- The two pieces of the positive-side record which can influence one
endpoint, given the union of the two full shells. -/
structure Screen (M E : Finset PlaneSite) (Z Y : Finset ↥(box n)) : Prop where
  strip : E ⊆ M
  shell : Y ⊆ Z

namespace Screen

variable (B : Screen M E Z Y)

def label (m : Pattern M) (z : Pattern Z) : Pattern E × Pattern Y :=
  (restrictPattern B.strip m, restrictPattern B.shell z)

def support (L : Layout n k U V M) : Finset ↥(box n) :=
  planeBlock (B.strip.trans L.middle_sub) ∪ Y

def event (n : ℕ) {Y : Finset ↥(box n)} (a : Pattern E × Pattern Y) : Set (BoxConfig n) :=
  planeEvent n a.1 ∩ patternEvent Y a.2

theorem event_local (L : Layout n k U V M) (a : Pattern E × Pattern Y) :
    EventLocal (B.support L) (event n a) := by
  intro σ τ he
  have hs := B.strip.trans L.middle_sub
  rw [event, planeEvent_eq hs]
  exact and_congr (patternEvent_local _ _ σ τ (fun i hi => he i (Finset.mem_union_left _ hi)))
    (patternEvent_local _ _ σ τ (fun i hi => he i (Finset.mem_union_right _ hi)))

theorem event_agree (L : Layout n k U V M) {a : Pattern E × Pattern Y}
    {σ τ : BoxConfig n} (hσ : σ ∈ event n a) (hτ : τ ∈ event n a)
    {i : ↥(box n)} (hi : i ∈ B.support L) : σ i = τ i := by
  have hs := B.strip.trans L.middle_sub
  rw [event, planeEvent_eq hs] at hσ hτ
  rcases Finset.mem_union.mp hi with h | h
  · exact patternEvent_agree hσ.1 hτ.1 h
  · exact patternEvent_agree hσ.2 hτ.2 h

theorem observed {m : Pattern M} {z : Pattern Z} {σ : BoxConfig n}
    (hm : σ ∈ planeEvent n m) (hz : σ ∈ patternEvent Z z) :
    σ ∈ event n (B.label m z) := by
  change readPattern M (planeBoxRead σ) = m at hm
  change readPattern Z σ = z at hz
  subst m z
  exact ⟨rfl, rfl⟩

theorem observed_iff {m : Pattern M} {z : Pattern Z} {σ : BoxConfig n}
    (hm : σ ∈ planeEvent n m) (hz : σ ∈ patternEvent Z z) (a : Pattern E × Pattern Y) :
    σ ∈ event n a ↔ B.label m z = a := by
  change readPattern M (planeBoxRead σ) = m at hm
  change readPattern Z σ = z at hz
  subst m z
  rw [Prod.ext_iff]
  rfl

end Screen

/-- A cut separates the left endpoint from the right endpoint and
crosses the fixed record only at its own strip and shell. Every relevant
crossing edge touches one recorded site. -/
structure ShellCut (L : Layout n k U V M) (B : Screen M E Z Y) where
  region : Set ↥(box n)
  reflected : ∀ i, (foldedBox n 0).flip i ∈ region ↔ i ∈ region
  left : ∀ i : ↥U, planeBlockSite L.left_sub i ∈ region
  right : ∀ i : ↥V, planeBlockSite L.right_sub i ∉ region
  middle : ∀ i : ↥M, planeBlockSite L.middle_sub i ∈ region →
    planeBlockSite L.middle_sub i ∈ B.support L
  top : ∀ i ∈ Z, i ∈ region → i ∈ B.support L
  crosses : ∀ i ∈ region, ∀ j ∉ region, boxJ n i j ≠ 0 ∨ boxJ n j i ≠ 0 →
    i ∈ planeBlock L.pins ∨ i ∈ B.support L ∨ (foldedBox n 0).flip i ∈ B.support L ∨
    j ∈ planeBlock L.pins ∨ j ∈ B.support L ∨ (foldedBox n 0).flip j ∈ B.support L

end UniqueCFT.Record
end
