module

public import UniqueCFT.Entropy.Partition.Sum
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! A square bound after arbitrary common pinning. Coordinates may be taken
in any rigid frame. The enlarged square, including its corners, separates
the charged region from the other systems. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

variable {ι : Type*} [DecidableEq ι]

/-- A closed square with lower corner (x,y) and prescribed side length. -/
def InSquare (x y l : ℝ) (z : ℂ) : Prop :=
  x ≤ z.re ∧ z.re ≤ x + l ∧ y ≤ z.im ∧ z.im ≤ y + l

/-- The complement of the open d-neighborhood in the maximum norm. -/
def Away (x y l d : ℝ) (z : ℂ) : Prop :=
  z.re ≤ x - d ∨ x + l + d ≤ z.re ∨ z.im ≤ y - d ∨ y + l + d ≤ z.im

/-- A single prescribed square, uniform over the still unmeasured sites
and the preceding spin record. -/
structure SquareAt (U : Finset ι) (S : Finset ι → Finset ι → ℝ)
    (pos : ι → ℂ) (C x y l d : ℝ) : Prop where
  bound : ∀ {Z P Q : Finset ι}, Z ⊆ U → P ⊆ U \ Z → Q ⊆ U \ Z → Disjoint P Q →
    (∀ i ∈ P, InSquare x y l (pos i)) →
    (∀ i ∈ Q, Away x y l d (pos i)) →
    info S Z P Q ≤ C * (1 + l / d)

/-- Pinned information upper bound in observation coordinates. -/
def SquareBound (U : Finset ι) (S : Finset ι → Finset ι → ℝ)
    (pos : ι → ℂ) (C d₀ : ℝ) : Prop :=
  ∀ {Z P Q : Finset ι}, Z ⊆ U → P ⊆ U \ Z → Q ⊆ U \ Z → Disjoint P Q →
    ∀ (x y l d : ℝ), 0 < l → 0 < d → d₀ ≤ d →
      (∀ i ∈ P, InSquare x y l (pos i)) →
      (∀ i ∈ Q, Away x y l d (pos i)) →
      info S Z P Q ≤ C * (1 + l / d)

variable {U P Q : Finset ι} {S : Finset ι → Finset ι → ℝ} {pos : ι → ℂ}
    {C d₀ : ℝ}

/-- A geometric square estimate gives the budget simultaneously for all
intermediate measurement stages. -/
theorem SquareAt.budget {x y l d : ℝ} (h : SquareAt U S pos C x y l d)
    (hP : P ⊆ U) (hQ : Q ⊆ U) (hd : 0 < d)
    (hp : ∀ i ∈ P, InSquare x y l (pos i))
    (hq : ∀ i ∈ Q, Away x y l d (pos i)) :
    Budget U S P Q (C * (1 + l / d)) := by
  have hd' : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨ha, hb, hc, he⟩ := hp i hi
    rcases hq i hj with h | h | h | h <;> linarith
  refine ⟨hd', fun Z hZ => h.bound hZ ?_ ?_ (hd'.mono Finset.sdiff_subset Finset.sdiff_subset)
    (fun i hi => hp i (Finset.sdiff_subset hi))
    (fun i hi => hq i (Finset.sdiff_subset hi))⟩ <;> grind

theorem SquareBound.squareAt (h : SquareBound U S pos C d₀)
    (x y l d : ℝ) (hl : 0 < l) (hd : 0 < d) (hd₀ : d₀ ≤ d) :
    SquareAt U S pos C x y l d :=
  ⟨fun hZ hP hQ hd' => h hZ hP hQ hd' x y l d hl hd hd₀⟩

theorem SquareBound.budget (h : SquareBound U S pos C d₀)
    (hP : P ⊆ U) (hQ : Q ⊆ U) (x y l d : ℝ) (hl : 0 < l) (hd : 0 < d) (hd₀ : d₀ ≤ d)
    (hp : ∀ i ∈ P, InSquare x y l (pos i))
    (hq : ∀ i ∈ Q, Away x y l d (pos i)) :
    Budget U S P Q (C * (1 + l / d)) := by
  exact (h.squareAt x y l d hl hd hd₀).budget hP hQ hd hp hq

end UniqueCFT.Entropy.Partition
