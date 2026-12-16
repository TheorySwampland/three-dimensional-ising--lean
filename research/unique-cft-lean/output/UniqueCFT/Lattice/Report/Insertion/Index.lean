module

public import UniqueCFT.Lattice.Report.OddRatio
public import UniqueCFT.Lattice.Report.CellUpdate

/-! Regrouping the fine offsets in an odd product of block ratios. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open QFTModel.Ising3D
open scoped Classical

variable {E : Type*} [AddCommMonoid E] {n m : ℕ}

theorem single_index (F : Site → E) : (∑ k : Index 1, F k.val) = F 0 := by
  have he : Seam.cell 1 0 = {0} := by
    ext z
    rw [Finset.mem_singleton,Seam.mem_cell]
    constructor
    · intro hz
      funext i
      specialize hz i
      simp only [smul_zero,sub_zero,Nat.cast_one,Pi.zero_apply] at hz ⊢
      omega
    rintro rfl i
    norm_num
  rw [Finset.sum_coe_sort (Seam.cell 1 0) F,he,Finset.sum_singleton]

theorem nested_index (hn : 0 < n) (hm : 0 < m) (ho : Odd m) (F : Site → E) :
    (∑ k : Index (n*m), F k.val) =
      ∑ i : Index n, ∑ j : Index m, F (i.val + n • j.val) := by
  have hd : (↑(Seam.cell m 0) : Set Site).PairwiseDisjoint (Seam.cell n) :=
    fun _ _ _ _ h => Seam.cell_disjoint _ h
  rw [Finset.sum_coe_sort (Seam.cell (n*m) 0) F,← partition_cell ho hn hm,
    Finset.sum_biUnion hd,Finset.sum_comm (s := (Finset.univ : Finset (Index n))),
    ← Finset.sum_coe_sort (Seam.cell m 0) (fun j => ∑ z ∈ Seam.cell n j, F z)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort (Seam.cell n j.val) F]
  exact (Fintype.sum_equiv (Formula.offset n j.val)
    (fun i => F (i.val + n • j.val)) (fun k => F k.val) (fun _ => rfl)).symm

end UniqueCFT.Report.Response.Block
end
