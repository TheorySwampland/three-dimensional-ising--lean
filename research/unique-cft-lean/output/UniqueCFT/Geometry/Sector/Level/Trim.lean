module

public import UniqueCFT.Geometry.Sector.Level.Mesh
import Mathlib.Tactic.Linarith

/-! Trim only the finite endpoints of each cell. The same width
fits every cell of the mesh and tends to zero while the mesh stays
fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

namespace Mesh

variable {m : ℕ}

def margin (m n : ℕ) : ℝ := min ((m:ℝ)⁻¹/4) (1/(n+1:ℝ))

theorem margin_pos (hm : 0 < m) (n : ℕ) : 0 < margin m n := by
  unfold margin
  exact lt_min (by positivity) (by positivity)

theorem margin_small (i : Index m) (n : ℕ) :
    left i + margin m n ≤ right i - margin m n := by
  have hh : margin m n ≤ (m:ℝ)⁻¹/4 := min_le_left _ _
  linarith only [hh,width i,show 0 ≤ (m:ℝ)⁻¹ by positivity]

theorem margin_limit (hm : 0 < m) : Tendsto (margin m) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (margin_pos hm n).le)
    (fun _ => min_le_right _ _)

def core (i : Index m) (n : ℕ) : Set ℝ :=
  {x | (i.val = lo m ∨ left i + margin m n ≤ x) ∧
    (i.val = hi m ∨ x ≤ right i - margin m n)}

theorem core_subset (hm : 0 < m) (i : Index m) (n : ℕ) : core i n ⊆ zone i := by
  intro x hx
  have hp := margin_pos hm n
  exact ⟨hx.1.imp_right ((lt_add_of_pos_right _ hp).trans_le ·),
    hx.2.imp_right (fun h => h.trans_lt (sub_lt_self _ hp))⟩

theorem core_isolated (hm : 0 < m) (i : Index m) (n : ℕ) : Isolated (zone i) (core i n) := by
  have hp := margin_pos hm n
  have ht : lo m < hi m := neg_lt_self (show 0 < (m:ℤ)^2 by positivity)
  have hl := eq_or_ne i.val (lo m)
  have hr := eq_or_ne i.val (hi m)
  rcases hl with h | h <;> rcases hr with g | g
  · exact (ht.ne (h.symm.trans g)).elim
  · simp only [zone,core,iff_true_intro h,g,true_or,false_or,true_and]
    intro H c d F G
    exact isolated_lower (sub_lt_self (right i) hp)
  · simp only [zone,core,h,iff_true_intro g,true_or,false_or,and_true]
    intro H c d F G
    exact isolated_upper (lt_add_of_pos_right (left i) hp)
  simp only [zone,core,h,g,false_or]
  intro H c d F G
  exact isolated_between (lt_add_of_pos_right _ hp) (margin_small i n) (sub_lt_self _ hp)

def cuts (m : ℕ) := Finset.univ.image (@left m) ∪ Finset.univ.image (@right m)

theorem core_cover (hm : 0 < m) (n : ℕ) (x : ℝ)
    (ht : ∀ z ∈ cuts m, margin m n ≤ |x-z|) : ∃ i : Index m, x ∈ core i n := by
  obtain ⟨i,hi⟩ := covers hm x
  refine ⟨i,hi.1.imp_right ?_,hi.2.imp_right ?_⟩
  · intro hl
    have he := ht (left i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at he
    linarith only [he]
  intro hr
  have he := ht (right i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [abs_of_nonpos (sub_nonpos.mpr hr)] at he
  linarith only [he]

def grid (hm : 0 < m) : Grid (Index m) where
  zone := zone
  core := core
  closed _ _ := closed_strip _ _ _ _
  subset := core_subset hm
  separate _ j h := disjoint_left.mpr fun _ hi hj => h (unique hm hi (zone_subset j hj))
  insert := core_isolated hm
  seams := cuts m
  width := margin m
  positive := margin_pos hm
  shrink := margin_limit hm
  full := core_cover hm

end Mesh

end UniqueCFT.Geometry.Sector.Level
end
