module

public import UniqueCFT.Lattice.Report.Polymer.Trace
public import UniqueCFT.Lattice.Report.Response.Block.Panel

/-! Compress a walk by retaining a coarse waypoint only when a
fine displacement reaches a full cell width. Returning along the
compressed walk closes it without an endpoint error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open IsingI.Harnack (radius_triangle radius_symm)
open scoped Classical

variable {n m : ℕ} {x y z p : Site} {S E : Finset Site}

theorem owner_distance (hn : 0 < n) (x y : Site) :
    n * latticeRadius (owner n x - owner n y) ≤ latticeRadius (x-y) + n := by
  rw [←Seam.radius_mul,smul_sub]
  have hx := Seam.cell_radius (owner_mem hn x)
  have hy := Seam.cell_radius (owner_mem hn y)
  have h₁ := radius_triangle (n • owner n x) x (n • owner n y)
  rw [radius_symm (n • owner n x) x] at h₁
  have h₂ := radius_triangle x y (n • owner n y)
  omega

private theorem owner_close (hn : 16 ≤ n) (hxy : latticeRadius (x-y) ≤ n)
    (hz : z ∈ around y 4) : owner n z ∈ around (owner n x) 4 := by
  have hp : 0 < n := by omega
  apply mem_around.mpr
  apply Nat.le_of_mul_le_mul_left _ hp
  have h := radius_triangle z y x
  rw [radius_symm y x] at h
  have := mem_around.mp hz
  have := owner_distance hp z x
  omega

private theorem Trace.shorter (h : Trace y z S m) (hn : 16 ≤ n) (x : Site) :
    ∃ q T l, Trace (owner n x) q T l ∧
      (S.biUnion (fun j => around j 4)).image (owner n) ⊆ T.biUnion (fun j => around j 4) ∧
      n*l ≤ 2*(latticeRadius (x-y)+m) := by
  have hp : 0 < n := by omega
  induction h generalizing x with
  | single y =>
    rcases le_total (latticeRadius (x-y)) n with hxy|hxy
    · refine ⟨_,_,_,Trace.single (owner n x),?_,by simp⟩
      simpa only [Finset.singleton_biUnion] using
        (show (around y 4).image (owner n) ⊆ around (owner n x) 4 from
          Finset.image_subset_iff.mpr fun _ hi => owner_close hn hxy hi)
    · refine ⟨_,_,_,Trace.next (owner n x) (Trace.single (owner n y)),?_,?_⟩
      · rw [Finset.singleton_biUnion]
        exact Finset.image_subset_iff.mpr fun _ hi =>
          Finset.mem_biUnion.mpr ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            owner_close hn (by rw [sub_self,latticeRadius_eq_zero.mpr rfl]; omega) hi⟩
      · rw [add_zero,Nat.mul_add,mul_zero]
        have := owner_distance hp x y
        omega
  | @next y j z S m _ ih =>
    rcases le_total (latticeRadius (x-y)) n with hxy|hxy
    · obtain ⟨q,T,l,ht,hs,hl⟩ := ih x
      refine ⟨q,T,l,ht,?_,by have := radius_triangle x y j; omega⟩
      refine Finset.image_subset_iff.mpr fun k hk => ?_
      obtain ⟨i,hi,hki⟩ := Finset.mem_biUnion.mp hk
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_biUnion.mpr ⟨_,ht.start,owner_close hn hxy hki⟩
      · exact hs (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨i,hi,hki⟩))
    · obtain ⟨q,T,l,ht,hs,hl⟩ := ih y
      refine ⟨_,_,_,Trace.next (owner n x) ht,?_,?_⟩
      · refine Finset.image_subset_iff.mpr fun k hk => ?_
        obtain ⟨i,hi,hki⟩ := Finset.mem_biUnion.mp hk
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_insert_of_mem ht.start,
            owner_close hn (by rw [sub_self,latticeRadius_eq_zero.mpr rfl]; omega) hki⟩
        · obtain ⟨u,hu,hku⟩ := Finset.mem_biUnion.mp
            (hs (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨i,hi,hki⟩)))
          exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_insert_of_mem hu,hku⟩
      · rw [Nat.mul_add]
        have := owner_distance hp x y
        omega

theorem Cover.compress (h : Cover p E m) (hn : 16 ≤ n) :
    ∃ k, Cover (owner n p) (E.image (owner n)) k ∧ n*k ≤ 8*n + 10*m := by
  obtain ⟨S,l,ht,hs,hl⟩ := h
  obtain ⟨q,T,k,hq,hT,hk⟩ := ht.shorter hn p
  have hu := hq.append hq.reverse
  rw [Finset.union_self] at hu
  refine ⟨k+k+8,⟨T,k+k,hu,(Finset.image_mono _ hs).trans hT,le_rfl⟩,?_⟩
  rw [sub_self,latticeRadius_eq_zero.mpr rfl] at hk
  rw [Nat.mul_add,Nat.mul_add]
  omega

end UniqueCFT.Report.Polymer
end
