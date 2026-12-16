module

public import UniqueCFT.Lattice.Report.Seam.Cell
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pair coarse lattice shells so that their half-distance is an integer.
The number of sites in a pair grows at most quadratically. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack (radius_triangle radius_symm)

def halfRadius (x : Site) := latticeRadius x / 2

variable {n m : ℕ} {x i j : Site} {S : Finset Site}

theorem halfRadius_le (hi : i ∈ box n) (hj : j ∈ box n) : halfRadius (j-i) ≤ n := by
  have hd := radius_triangle j 0 i
  rw [radius_symm 0 i,sub_zero,sub_zero] at hd
  have hx := mem_box_iff_latticeRadius_le.mp hi
  have hy := mem_box_iff_latticeRadius_le.mp hj
  unfold halfRadius
  omega

private theorem shell_size (s : Finset Site) (h : ∀ j ∈ s, halfRadius j = m) :
    (s.card : ℝ) ≤ 200 * ((m : ℝ)+1)^2 := by
  have hu : s ⊆ box (2*m+1) := by
    intro j hj
    have hh := h j hj
    unfold halfRadius at hh
    exact mem_box_iff_latticeRadius_le.mpr (by omega)
  by_cases hm : m = 0
  · apply (Nat.cast_le.mpr (Finset.card_le_card hu)).trans
    rw [box_card_cast,hm]
    norm_num
  have hsub : box (2*m-1) ⊆ box (2*m+1) := fun _ hx =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans (by omega))
  have hm' : s ⊆ box (2*m+1) \ box (2*m-1) := by
    intro j hj
    have hh := h j hj
    unfold halfRadius at hh
    refine Finset.mem_sdiff.mpr ⟨hu hj, fun hj' => ?_⟩
    have := mem_box_iff_latticeRadius_le.mp hj'
    omega
  apply (Nat.cast_le.mpr (Finset.card_le_card hm')).trans
  rw [Finset.card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub),
    box_card_cast,box_card_cast,Nat.cast_sub (by omega : 1 ≤ 2*m)]
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) m,sq_nonneg (m : ℝ)]

theorem fiber_size (S : Finset Site) (i : Site) (m : ℕ) :
    ((S.filter fun j => halfRadius (j-i) = m).card : ℝ) ≤ 200 * ((m : ℝ)+1)^2 := by
  let T := S.filter fun j => halfRadius (j-i) = m
  have hinj : Function.Injective (fun j : Site => j-i) := fun _ _ h => by simpa using h
  have he : T.card = (T.image fun j => j-i).card :=
    (Finset.card_image_of_injective _ hinj).symm
  change (T.card : ℝ) ≤ _
  rw [he]
  apply shell_size
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp hj).2

/-- A uniform estimate multiplied by squared half-distance is summed
one shell at a time. Only an upper bound on the outer diameter is used. -/
theorem sum_shells {w : Site → ℝ} {v : ℕ → ℝ} (hi : i ∈ box n) (hs : S ⊆ box n)
    (hv : ∀ m, 0 ≤ v m)
    (hw : ∀ j ∈ S, w j * ((halfRadius (j-i) : ℝ)+1)^2 ≤ v (halfRadius (j-i))) :
    ∑ j ∈ S, w j ≤ 200 * ∑ m ∈ Finset.range (n+1), v m := by
  have hmap : ∀ j ∈ S, halfRadius (j-i) ∈ Finset.range (n+1) :=
    fun _ hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (halfRadius_le hi (hs hj)))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => halfRadius (j-i)) hmap w, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  let T := S.filter fun j => halfRadius (j-i) = m
  have hd : 0 < ((m : ℝ)+1)^2 := by positivity
  apply le_of_mul_le_mul_right _ hd
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _j ∈ T, v m := Finset.sum_le_sum fun j hj => by
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      simpa only [hj'] using hw j hj
    _ = (T.card : ℝ) * v m := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (fiber_size S i m) (hv m)).trans_eq (by ring)

end UniqueCFT.Report.Response.Block
end
