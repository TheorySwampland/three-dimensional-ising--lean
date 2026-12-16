module

public import UniqueCFT.Lattice.Report.Polymer.Pieces
public import UniqueCFT.Lattice.Report.Polymer.Compress
public import UniqueCFT.Lattice.Report.Polymer.Rate

/-! A translated fine reading occupies a compressed family of coarse
cells. Each point of contact can be used as its new root. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le box_card_cast)
open IsingI.Harnack (radius_triangle radius_symm)
open scoped Classical Topology

variable {p q u x y z i : Site} {S T E F : Finset Site} {n m l k : ℕ}

open Response.Block (owner)

def footprint (n : ℕ) (S : Finset Site) (k : Site) :=
  (S.image fun x => x+k).image (owner n)

def length (n l : ℕ) := 3*(8+(10*l)/n)+8

def κ := radius * budget^729

theorem κ_pos : 0 < κ :=
  mul_pos (zero_lt_one.trans radius_gt) (pow_pos (zero_lt_one.trans budget_gt) _)

theorem Trace.shift (h : Trace x y S m) (u : Site) :
    Trace (x+u) (y+u) (S.image fun z => z+u) m := by
  induction h with
  | single p =>
    rw [Finset.image_singleton]
    exact Trace.single _
  | next x _ ih =>
    simpa only [Finset.image_insert,add_sub_add_right_eq_sub] using Trace.next (x+u) ih

theorem Cover.shift (h : Cover p S m) (u : Site) :
    Cover (p+u) (S.image fun z => z+u) m := by
  obtain ⟨T,l,ht,hs,hl⟩ := h
  refine ⟨_,_,ht.shift u,?_,hl⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨z,hz,hj'⟩ := Finset.mem_biUnion.mp (hs hj)
  exact Finset.mem_biUnion.mpr ⟨z+u,Finset.mem_image_of_mem (fun x => x+u) hz,
    mem_around.mpr (by rw [add_sub_add_right_eq_sub]; exact mem_around.mp hj')⟩

theorem Cover.recenter (h : Cover p S m) (hi : i ∈ S) : Cover i S (3*m+8) := by
  have he := mem_around.mp (h.radius hi)
  rw [radius_symm] at he
  obtain ⟨T,l,ht,hs,hl⟩ := h
  refine ⟨_,_,ht.detour i,?_,by omega⟩
  intro j hj
  obtain ⟨z,hz,he⟩ := Finset.mem_biUnion.mp (hs hj)
  exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_insert_of_mem hz,he⟩

theorem Cover.footprint (h : Cover p S m) (hn : 16 ≤ n) (u : Site)
    (hi : i ∈ footprint n S u) : Cover i (footprint n S u) (length n m) := by
  obtain ⟨l,hc,hl⟩ := (h.shift u).compress hn
  have he : l ≤ 8+10*m/n := by
    have hh : l - 8 ≤ 10*m/n := by
      rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm,Nat.mul_sub]
      omega
    omega
  exact (hc.recenter hi).mono (Finset.Subset.refl _) (by unfold length; omega)

end UniqueCFT.Report.Polymer
end
