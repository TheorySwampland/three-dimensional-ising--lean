module

public import UniqueCFT.Lattice.Report.Polymer.Trace

/-! Closed walks compose at any visited vertex. A short detour then
allows composition at every site covered by the first walk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le box_card_cast)
open IsingI.Harnack (radius_triangle radius_symm)
open scoped Classical Topology

variable {p q u x y z i : Site} {S T E F : Finset Site} {n m l k : ℕ}

namespace Trace

theorem splice (h : Trace x y S m) (hi : i ∈ S) (g : Trace i i T n) :
    Trace x y (S ∪ T) (m+n) := by
  induction h with
  | single p =>
    obtain rfl := Finset.mem_singleton.mp hi
    simpa only [Finset.singleton_union,Finset.insert_eq_of_mem g.start,zero_add] using g
  | @next x y z S m h ih =>
    rcases Finset.mem_insert.mp hi with he|he
    · subst i
      rw [Finset.union_comm,add_comm]
      exact g.append (Trace.next x h)
    · rw [Finset.insert_union,add_assoc]
      exact Trace.next x (ih he)

theorem detour (h : Trace i i T n) (p : Site) :
    Trace p p (insert p T) (latticeRadius (i-p) + (n + latticeRadius (i-p))) := by
  have hh := Trace.next p (h.append (Trace.next i (Trace.single p)))
  rw [radius_symm p i,add_zero,Finset.union_insert,Finset.union_singleton,
    Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h.start),Finset.insert_idem] at hh
  exact hh

theorem distance (h : Trace x y S m) (hi : i ∈ S) : latticeRadius (i-x) ≤ m := by
  induction h with
  | single p =>
    obtain rfl := Finset.mem_singleton.mp hi
    rw [sub_self,latticeRadius_eq_zero.mpr rfl]
  | @next x y z S m h ih =>
    rcases Finset.mem_insert.mp hi with he|he
    · rw [he,sub_self,latticeRadius_eq_zero.mpr rfl]
      exact Nat.zero_le _
    · rw [radius_symm x y,Nat.add_comm]
      exact (radius_triangle i y x).trans (Nat.add_le_add_right (ih he) _)

theorem size (h : Trace x y S m) : S.card ≤ m+1 := by
  induction h with
  | single p => simp
  | @next x y z S m h ih =>
    by_cases he : x = y
    · subst x
      rw [Finset.insert_eq_of_mem h.start]
      omega
    have hp : 0 < latticeRadius (x-y) := Nat.pos_of_ne_zero
      (mt latticeRadius_eq_zero.mp (sub_ne_zero.mpr he))
    have hu := Finset.card_insert_le x S
    omega

end Trace

namespace Cover

theorem small (h : E ⊆ around p 4) : Cover p E 8 := by
  exact ⟨{p},0,Trace.single p,by simpa using h,le_rfl⟩

theorem mono (h : Cover p E m) (hf : F ⊆ E) (hn : m ≤ n) : Cover p F n := by
  obtain ⟨S,l,ht,hs,hl⟩ := h
  exact ⟨S,l,ht,hf.trans hs,hl.trans hn⟩

theorem root (h : Cover p E m) : Cover p (insert p E) m := by
  obtain ⟨S,l,ht,hs,hl⟩ := h
  refine ⟨S,l,ht,Finset.insert_subset ?_ hs,hl⟩
  exact Finset.mem_biUnion.mpr ⟨p,ht.start,mem_around.mpr
    (by rw [sub_self,latticeRadius_eq_zero.mpr rfl]; decide)⟩

theorem attach (h : Cover p E m) (hi : i ∈ E) (g : Cover i F n) :
    Cover p (E ∪ F) (m+n) := by
  obtain ⟨S,l,ht,hs,hl⟩ := h
  obtain ⟨T,k,hu,hr,hk⟩ := g
  obtain ⟨q,hq,hi⟩ := Finset.mem_biUnion.mp (hs hi)
  refine ⟨_,_,ht.splice hq (hu.detour q),?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨z,hz,he⟩ := Finset.mem_biUnion.mp (hs hx)
      exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_union_left _ hz,he⟩
    obtain ⟨z,hz,he⟩ := Finset.mem_biUnion.mp (hr hx)
    exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_union_right _ (Finset.mem_insert_of_mem hz),he⟩
  · have := mem_around.mp hi
    omega

theorem join (h : Cover p E m) (g : Cover p F n) : Cover p (E ∪ F) (m+n) :=
  (h.root.attach (Finset.mem_insert_self _ _) g).mono
    (Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)) le_rfl

theorem radius (h : Cover p E m) : E ⊆ around p m := by
  obtain ⟨S,l,ht,hs,hl⟩ := h
  intro x hx
  obtain ⟨z,hz,he⟩ := Finset.mem_biUnion.mp (hs hx)
  exact mem_around.mpr ((radius_triangle x z p).trans
    ((Nat.add_le_add (mem_around.mp he) (ht.distance hz)).trans (by omega)))

theorem count (h : Cover p E m) : E.card ≤ 729*m := by
  obtain ⟨S,l,ht,hs,hl⟩ := h
  have hb : (box 4).card = 729 := by
    have h' : ((box 4).card:ℝ) = 729 := (box_card_cast 4).trans (by norm_num)
    exact_mod_cast h'
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  have hh (z) : (around z 4).card ≤ 729 := Finset.card_image_le.trans hb.le
  refine (Finset.sum_le_sum (fun z _ => hh z)).trans ?_
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (ht.size.trans (by omega))

theorem finite (p : Site) (E : Finset Site) : ∃ m, Cover p E m := by
  induction E using Finset.induction_on with
  | empty => exact ⟨8,small (Finset.empty_subset _)⟩
  | @insert i E _ ih =>
    obtain ⟨m,h⟩ := ih
    have hi : Cover p {i} (latticeRadius (i-p) + (0 + latticeRadius (i-p)) + 8) := by
      refine ⟨_,_,(Trace.single i).detour p,?_,le_rfl⟩
      exact Finset.singleton_subset_iff.mpr (Finset.mem_biUnion.mpr ⟨i,by simp,
        mem_around.mpr (by rw [sub_self,latticeRadius_eq_zero.mpr rfl]; decide)⟩)
    exact ⟨_,by rw [← Finset.singleton_union]; exact hi.join h⟩

end Cover

end UniqueCFT.Report.Polymer
end
