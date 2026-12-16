module

public import UniqueCFT.Observation.Priority
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Piecewise

/-! Deterministic masks for revealing the observation one cell at a time.
A mask records the always visible boundary and a family of cells. Its
region may be used for restricted distributions as well as pointwise data. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Finset

/-- The cells may include frozen boundary cells. These contribute zero
to every order of revelation. -/
structure Mask (ι X : Type*) where
  boundary : Set X
  cell : ι → Set X

namespace Mask

variable {ι X D A Ω : Type*} (m : Mask ι X)

/-- Visible region, consisting of the fixed boundary and the revealed cells. -/
def region (S : Finset ι) : Set X := m.boundary ∪ ⋃ z ∈ S, m.cell z

theorem mem_region {S : Finset ι} {x : X} :
    x ∈ m.region S ↔ x ∈ m.boundary ∨ ∃ z ∈ S, x ∈ m.cell z := by
  simp [region]

@[simp] theorem region_empty : m.region ∅ = m.boundary := by simp [region]

theorem region_univ [Fintype ι] (hc : ∀ x, ∃ z, x ∈ m.cell z) :
    m.region univ = Set.univ := by
  ext x
  simp [mem_region, hc x]

theorem region_mono : Monotone m.region := by
  intro S T h x hx
  rw [mem_region] at hx ⊢
  exact hx.imp_right fun ⟨z, hz, hx⟩ => ⟨z, h hz, hx⟩

theorem disjoint_region {z : ι} {S : Finset ι} (hz : z ∉ S)
    (hb : Disjoint (m.cell z) m.boundary)
    (hc : ∀ w, z ≠ w → Disjoint (m.cell z) (m.cell w)) :
    Disjoint (m.cell z) (m.region S) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases (m.mem_region.mp hy) with hy | ⟨w, hw, hy⟩
  · exact Set.disjoint_left.mp hb hx hy
  · exact Set.disjoint_left.mp (hc w (fun h => hz (h ▸ hw))) hx hy

/-- Restriction to the local box uses the same mask. -/
def pullback (r : D → X) : Mask ι D := ⟨r ⁻¹' m.boundary, fun z => r ⁻¹' m.cell z⟩

@[simp] theorem region_pullback (r : D → X) (S : Finset ι) :
    (m.pullback r).region S = r ⁻¹' m.region S := by
  ext x
  simp only [mem_region, pullback, Set.mem_preimage]

/-- At the lattice cutoff one may switch two arrays of actual data.
For a distribution the corresponding operation is restriction to the
two regions, without any assumption of pointwise field values. -/
def observation (S : Finset ι) (signal noise : X → A) : X → A := by
  classical
  exact (m.region S).piecewise signal noise

theorem observation_of_mem {S : Finset ι} {x : X} (hx : x ∈ m.region S) (signal noise : X → A) :
    m.observation S signal noise x = signal x := by
  simp [observation, Set.piecewise, hx]

theorem observation_of_notMem {S : Finset ι} {x : X} (hx : x ∉ m.region S) (signal noise : X → A) :
    m.observation S signal noise x = noise x := by
  simp [observation, Set.piecewise, hx]

theorem observation_pullback (r : D → X) (S : Finset ι) (signal noise : X → A) :
    (m.pullback r).observation S (signal ∘ r) (noise ∘ r) = m.observation S signal noise ∘ r := by
  ext x
  by_cases hx : r x ∈ m.region S
  · exact ((m.pullback r).observation_of_mem (by simpa using hx) _ _).trans
      (m.observation_of_mem hx _ _).symm
  · exact ((m.pullback r).observation_of_notMem (by simpa using hx) _ _).trans
      (m.observation_of_notMem hx _ _).symm

variable [DecidableEq ι]

theorem region_insert (S : Finset ι) (z : ι) :
    m.region (insert z S) = m.region S ∪ m.cell z := by
  ext x
  simp only [mem_region, mem_insert, Set.mem_union]
  constructor
  · rintro (h | ⟨w, rfl | h, hw⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr hw
    · exact Or.inl (Or.inr ⟨w, h, hw⟩)
  · rintro ((h | ⟨w, h, hw⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨w, Or.inr h, hw⟩
    · exact Or.inr ⟨z, Or.inl rfl, h⟩

theorem observation_insert (S : Finset ι) (z : ι) (signal noise : X → A)
    {x : X} (hx : x ∉ m.cell z) :
    m.observation (insert z S) signal noise x = m.observation S signal noise x := by
  by_cases h : x ∈ m.region S
  · rw [m.observation_of_mem h, m.observation_of_mem (by rw [region_insert]; exact Or.inl h)]
  · rw [m.observation_of_notMem h, m.observation_of_notMem (by simp [region_insert, hx, h])]

/-- All deterministic masked contrasts can be grouped into the form
needed by the priority and covariance identities. -/
theorem increment (L : Set X → Ω → ℝ) (z : ι) (S : Finset ι) :
    cellIncrement (L ∘ m.region) z S = L (m.region S ∪ m.cell z) - L (m.region S) := by
  simp only [cellIncrement, Function.comp_apply, region_insert]

theorem frozen [Fintype ι] (L : Set X → Ω → ℝ) {z : ι} (hz : m.cell z ⊆ m.boundary) :
    averageIncrement (L ∘ m.region) z = 0 := by
  apply Finset.expect_eq_zero
  intro π _
  have hs : m.cell z ⊆ m.region (π.predecessors z) := hz.trans Set.subset_union_left
  rw [m.increment, Set.union_eq_self_of_subset_right hs, sub_self]

end Mask

end UniqueCFT.Observation
end
