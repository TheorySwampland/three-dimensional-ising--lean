module

public import UniqueCFT.Observation.Tiling
public import UniqueCFT.Observation.Cell

/-! Reindexing the concrete cubical layers for the scalar estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open Finset

/-- Enumerate a finite set of physical cells by consecutive natural numbers. -/
def block (s : Finset Index) (f : Index → Cell) : Block where
  size := Fintype.card s
  cell i := f ((Fintype.equivFin s).symm i)

@[simp] theorem block_size (s : Finset Index) (f : Index → Cell) :
    (block s f).size = #s := Fintype.card_coe _

/-- Transfer any pointwise condition without reference to the enumeration. -/
theorem block_forall (s : Finset Index) (f : Index → Cell) (P : Cell → Prop) :
    (∀ i, P ((block s f).cell i)) ↔ ∀ z ∈ s, P (f z) := by
  constructor
  · intro h z hz
    simpa [block] using h ((Fintype.equivFin s) ⟨z, hz⟩)
  · exact fun h i => h _ ((Fintype.equivFin s).symm i).2

/-- Reindexing preserves the exact signed cell sum. -/
theorem block_total (s : Finset Index) (f : Index → Cell) :
    (block s f).total = ∑ z ∈ s, (f z).raw := by
  rw [← sum_attach]
  exact (Fintype.equivFin s).symm.sum_comp (fun z : ↥s => (f z).raw)

/-- Realize an actual grid layer with the two reflection classes. -/
def cellLayer (N M k : ℕ) (f : Index → Cell) : Layer where
  ordinary := block (ordinary N M k) f
  exceptional := block (exceptional N M k) f

theorem cellLayer_total (N M k : ℕ) (f : Index → Cell) :
    (cellLayer N M k f).total = ∑ z ∈ layer N k, (f z).raw := by
  simp only [Layer.total, cellLayer, block_total, sum_layer N M k]

theorem cellLayer_counts (N M k : ℕ) (f : Index → Cell) :
    ((cellLayer N M k f).ordinary.size : ℝ) ≤ 960 * (N : ℝ) ^ 3 ∧
    ((cellLayer N M k f).exceptional.size : ℝ) ≤ 960 * (M : ℝ) * (N : ℝ) ^ 2 := by
  simpa only [cellLayer, block_size] using counts N M k

end UniqueCFT.Observation.Tiling
end
