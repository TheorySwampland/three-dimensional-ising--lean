module

public import UniqueCFT.Lattice.Report.Polymer.Footprint
public import UniqueCFT.Lattice.Report.CellUpdate
public import UniqueCFT.Lattice.Report.Response.Block.Mean

/-! A translated footprint meets a specified coarse neighborhood
only if a site of the piece and a fine site of the neighborhood
witness the translation. Counting pairs gives a volume bound which
is uniform in the position and in the ambient finite table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {n : ℕ}

theorem near_count (n : ℕ) (i : Site) :
    ((around i 3).biUnion (Seam.cell n)).card ≤ 343*n^3 := by
  refine Finset.card_biUnion_le.trans ?_
  have hh (z) : (Seam.cell n z).card = n^3 := by
    rw [← Fintype.card_coe,← Fintype.card_congr (Formula.offset n z)]
    exact (Fintype.card_coe _).trans (cell_card n)
  simp_rw [hh]
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (around_card i)

theorem owner_region {S : Finset Site} {z : Site} (hn : 0 < n)
    (hz : owner n z ∈ S) : z ∈ S.biUnion (Seam.cell n) := by
  rw [Finset.mem_biUnion]
  exact ⟨owner n z,hz,owner_mem hn z⟩

theorem touch_count (hn : 0 < n) (S I J : Finset Site) :
    (I.filter fun k => ¬ Disjoint (footprint n S k) J).card ≤
      S.card * (J.biUnion (Seam.cell n)).card := by
  let U := J.biUnion (Seam.cell n)
  have hs : (I.filter fun k => ¬ Disjoint (footprint n S k) J) ⊆
      (S ×ˢ U).image (fun p => p.2-p.1) := by
    intro k hk
    obtain ⟨q,hq,hq'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hk).2
    unfold footprint at hq
    obtain ⟨z,hz,hzq⟩ := Finset.mem_image.mp hq
    have hs' : owner n z ∈ J := hzq.symm ▸ hq'
    have hh := owner_region (S := J) (z := z) hn hs'
    obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hz
    have hv : z-x = k := by rw [← hxz,add_sub_cancel_left]
    exact Finset.mem_image.mpr ⟨(x,z),Finset.mem_product.mpr ⟨hx,hh⟩,hv⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq (Finset.card_product _ _))

theorem contact_count {A : Type} (hn : 0 < n) (b : Piece A) (I : Finset Site) (i : Site) :
    (I.filter fun k => ¬ Disjoint (footprint n b.sites k) (around i 3)).card ≤
      729*b.length*(343*n^3) :=
  (touch_count hn b.sites I (around i 3)).trans (Nat.mul_le_mul b.cover.count (near_count n i))

end UniqueCFT.Report.Polymer
end
