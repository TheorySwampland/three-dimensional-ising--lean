module

public import StressTensor.Affine.Partition.Geometry
import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform counts in every translated ball. The centres used by a
partition can later be summed relative to a different observation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Partition

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open IsingI.Harnack (radius_triangle radius_symm)
open UniqueCFT.Report.Seam (radius_mul)

/-- The bound is independent of the offset and the original region. -/
def Packed (J : Finset Site) (s : ℕ) (C : ℝ) : Prop :=
  ∀ p : Site, ∀ M : ℝ, 1 ≤ M →
    ((J.filter fun z => (latticeRadius (z-p):ℝ) ≤ M*s).card : ℝ) ≤ C*M^3

variable {s w N : ℕ} {l M : ℝ} {J : Finset Site} {o : Site}

private theorem triangle (i j k : Site) :
    (latticeRadius (i-k):ℝ) ≤ (latticeRadius (i-j):ℝ) + latticeRadius (j-k) := by
  exact_mod_cast radius_triangle i j k

private theorem grid_distance {x y : Site} (hx : x ∈ grid w N o) (hy : y ∈ grid w N o)
    (hw : 0 < (w:ℝ)) (hd : (latticeRadius (x-y):ℝ) ≤ 2*M*s) :
    x ∈ grid w ⌊2*M*s/w⌋₊ y := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  rw [add_sub_add_left_eq_sub, ← smul_sub, radius_mul, Nat.cast_mul] at hd
  refine Finset.mem_image.mpr ⟨i-j, mem_box_iff_latticeRadius_le.mpr
    (Nat.le_floor ((le_div_iff₀' hw).mpr hd)), ?_⟩
  rw [smul_sub, add_assoc, add_sub_cancel]

private theorem grid_count (hl : 0 < l) (hw : 0 < (w:ℝ)) (hs : l*s ≤ 8*(w:ℝ))
    (hM : 1 ≤ M) (y : Site) :
    ((grid w ⌊2*M*s/w⌋₊ y).card:ℝ) ≤ (32/l+1)^3*M^3 := by
  let n := ⌊2*M*s/w⌋₊
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hn : (n:ℝ) ≤ 2*M*s/w := Nat.floor_le (by positivity)
  have hk : 2*M*s/(w:ℝ) ≤ 16/l*M := by
    rw [div_le_iff₀ hw, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hs hm.le]
  have hc : 2*(n:ℝ)+1 ≤ (32/l+1)*M := by
    rw [show 32/l = 2*(16/l) by ring]
    linarith only [hM, hk, hn]
  have hcard : ((grid w n y).card:ℝ) ≤ ((box n).card:ℝ) := by
    exact_mod_cast (show (grid w n y).card ≤ (box n).card from Finset.card_image_le)
  rw [← mul_pow]
  exact hcard.trans ((box_card_cast n).le.trans (pow_le_pow_left₀ (by positivity) hc 3))

theorem packed (hl : 0 < l) (hw : 0 < (w:ℝ)) (hs : l*s ≤ 8*(w:ℝ))
    (hJ : J ⊆ grid w N o) : Packed J s ((32/l+1)^3) := by
  intro p M hM
  let S := J.filter fun z => (latticeRadius (z-p):ℝ) ≤ M*s
  rcases S.eq_empty_or_nonempty with he | ⟨y,hy⟩
  · change (S.card:ℝ) ≤ _
    rw [he, Finset.card_empty, Nat.cast_zero]
    have hm : 0 < M := zero_lt_one.trans_le hM
    positivity
  have hsub : S ⊆ grid w ⌊2*M*s/w⌋₊ y := by
    intro x hx
    obtain ⟨hx',h₁⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy',h₂⟩ := Finset.mem_filter.mp hy
    apply grid_distance (hJ hx') (hJ hy') hw
    have ht := triangle x p y
    rw [radius_symm p y] at ht
    linarith
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (grid_count hl hw hs hM y)

/-- Retain just those centres whose hat meets the finite set. -/
theorem packed_grid (hl : 0 < l) (hl' : l ≤ 1) (hM : 1 ≤ M) (hw : 0 < (w:ℝ))
    (h₁ : l*s ≤ 8*(w:ℝ)) (h₂ : 4*(w:ℝ) ≤ l*s) (o : Site) (D : Finset Site)
    (hD : ∀ i ∈ D, (latticeRadius (i-o):ℝ) ≤ M*s) :
    ∃ J : Finset Site, (J.card:ℝ) ≤ (8*(32/l+1)^3)*M^3 ∧
      Packed J s ((32/l+1)^3) ∧
      (∀ x ∈ J, (latticeRadius (x-o):ℝ) ≤ (M+1)*s) ∧
      (∀ i ∈ D, ∑ x ∈ J, weight w x i = 1) := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (M*s/(w:ℝ))
  let S := grid w n o
  let J := S.filter fun x => (latticeRadius (x-o):ℝ) ≤ (M+1)*s
  have hj : J ⊆ S := Finset.filter_subset _ _
  have hp := packed hl hw h₁ hj
  have hx (x : Site) (h : x ∈ J) := (Finset.mem_filter.mp h).2
  refine ⟨J, ?_, hp, hx, ?_⟩
  · have h := hp o (M+1) (by linarith)
    rw [Finset.filter_true_of_mem hx] at h
    refine h.trans ?_
    rw [show 8*(32/l+1)^3*M^3 = (32/l+1)^3*(2*M)^3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith) (by linarith) 3) (by positivity)
  intro i hi
  refine (Finset.sum_subset hj ?_).trans (sum_grid hw o i
    ((hD i hi).trans_lt ((div_lt_iff₀' hw).mp hn)))
  intro x hxs hxj
  apply weight_zero hw
  have h : ¬(latticeRadius (x-o):ℝ) ≤ (M+1)*s := fun e => hxj (Finset.mem_filter.mpr ⟨hxs,e⟩)
  have ht := triangle x i o
  rw [radius_symm x i] at ht
  linarith [hD i hi, mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) s)]

end StressTensor.Affine.Partition
end
