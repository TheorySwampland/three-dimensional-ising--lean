module

public import UniqueCFT.Observation.TilingTable
public import UniqueCFT.Observation.TelescopeIndex

/-! The physical positions of the labels used in the revelation order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

/-- An ordinary or exceptional layer label selects one physical cell. -/
def layerEquiv (N M k : ℕ) (f : Index → Cell) :
    (cellLayer N M k f).Index ≃ ↥(layer N k) :=
  ((Equiv.sumCongr (Fintype.equivFin ↥(ordinary N M k)).symm
    (Fintype.equivFin ↥(exceptional N M k)).symm).trans
    (Equiv.Finset.union _ _ (disjoint N M k))).trans
    (Set.equivOfEq (congrArg (fun s : Finset Index => (s : Set Index)) (partition N M k)))

theorem cellLayer_cell (N M k : ℕ) (f : Index → Cell) (i : (cellLayer N M k f).Index) :
    (cellLayer N M k f).cell i = f (layerEquiv N M k f i) := by
  cases i <;> rfl

theorem layerEquiv_ordinary (N M k : ℕ) (f : Index → Cell)
    (i : Fin (cellLayer N M k f).ordinary.size) :
    (layerEquiv N M k f (.inl i)).val ∈ ordinary N M k :=
  ((Fintype.equivFin ↥(ordinary N M k)).symm i).property

theorem layerEquiv_exceptional (N M k : ℕ) (f : Index → Cell)
    (i : Fin (cellLayer N M k f).exceptional.size) :
    (layerEquiv N M k f (.inr i)).val ∈ exceptional N M k :=
  ((Fintype.equivFin ↥(exceptional N M k)).symm i).property

/-- A position with a distinguished core and separately indexed outer layers. -/
abbrev GridParts (N K : ℕ) :=
  ↥(layer N 0) ⊕ (Σ i : Fin K, ↥(layer N (i.val + 1)))

/-- Put the core at layer zero and shift the outer layer labels by one. -/
def combineParts (N K : ℕ) : GridParts N K → ↥(grid N K)
  | .inl z => ⟨(0, z.val), mem_grid.mpr ⟨Nat.zero_le _, z.property⟩⟩
  | .inr ⟨i, z⟩ => ⟨(i.val + 1, z.val), mem_grid.mpr ⟨i.isLt, z.property⟩⟩

theorem combineParts_bijective (N K : ℕ) : Function.Bijective (combineParts N K) := by
  constructor
  · rintro (z | ⟨i, z⟩) (w | ⟨j, w⟩) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p => p.val.2) h))
    · have he : 0 = j.val + 1 := congrArg (fun p => p.val.1) h
      omega
    · have he : i.val + 1 = 0 := congrArg (fun p => p.val.1) h
      omega
    · have he : i.val + 1 = j.val + 1 := congrArg (fun p => p.val.1) h
      have hij : i = j := Fin.ext (Nat.succ.inj he)
      subst j
      have hzw : z = w := Subtype.ext (congrArg (fun p => p.val.2) h)
      rw [hzw]
  · rintro ⟨⟨k, z⟩, hz⟩
    obtain ⟨hk, hm⟩ := mem_grid.mp hz
    cases k with
    | zero => exact ⟨.inl ⟨z, hm⟩, rfl⟩
    | succ k => exact ⟨.inr ⟨⟨k, hk⟩, ⟨z, hm⟩⟩, rfl⟩

/-- Every label in the telescope is identified with exactly one physical
position including its layer and all three grid coordinates. -/
def gridEquiv (N M K : ℕ) (covariance boundary : ℝ) (f : Position → Cell) :
    (gridTable N M K covariance boundary f).Index ≃ ↥(grid N K) :=
  (Equiv.sumCongr (layerEquiv N M 0 (fun z => f (0, z)))
    (Equiv.sigmaCongrRight (fun i : Fin K =>
      layerEquiv N M (i.val + 1) (fun z => f (i.val + 1, z))))).trans
        (Equiv.ofBijective (combineParts N K) (combineParts_bijective N K))

/-- The identification preserves all three entries of the scalar cell record. -/
theorem gridTable_cell (N M K : ℕ) (covariance boundary : ℝ) (f : Position → Cell)
    (i : (gridTable N M K covariance boundary f).Index) :
    (gridTable N M K covariance boundary f).cell i =
      f (gridEquiv N M K covariance boundary f i) := by
  rcases i with i | ⟨j, i⟩
  · exact cellLayer_cell N M 0 (fun z => f (0, z)) i
  · exact cellLayer_cell N M (j.val + 1) (fun z => f (j.val + 1, z)) i

end UniqueCFT.Observation.Tiling
end
