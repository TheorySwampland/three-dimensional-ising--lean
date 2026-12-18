module

public import StressTensor.Affine.Partition.Weight
import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite grid with bounded cost. Only the values in the enlarged cube
are required for any localized velocity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Partition

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open IsingI.Harnack (radius_triangle)
open UniqueCFT.Report.Seam (radius_mul)

variable {l M : ℝ} {w s : ℕ}

theorem mesh (hl : 0 < l) :
    ∀ᶠ s : ℕ in atTop, ∃ w : ℕ, 0 < (w:ℝ) ∧ l*s ≤ 8*(w:ℝ) ∧ 4*(w:ℝ) ≤ l*s := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((8:ℝ)/l))] with s hs
  have hs' : 8 ≤ (s:ℝ) * l := (div_le_iff₀ hl).mp hs
  refine ⟨⌊l*s/4⌋₊, ?_, ?_, ?_⟩
  · linarith [Nat.lt_floor_add_one (l*s/4)]
  · linarith [Nat.lt_floor_add_one (l*s/4)]
  · linarith [Nat.floor_le (show 0 ≤ l*s/4 by positivity)]

private theorem cost {N : ℕ} (hl : 0 < l) (hM : 1 ≤ M) (hw : 0 < (w:ℝ))
    (hw' : l*s ≤ 8*(w:ℝ)) (hN : (N:ℝ) ≤ M*s/w + 1) (o : Site) :
    ((grid w N o).card:ℝ) ≤ (16/l+3)^3 * M^3 := by
  have hm : 0 ≤ M := by linarith
  have hk : M*s/(w:ℝ) ≤ 8/l*M := by
    rw [div_le_iff₀ hw, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hw' hm]
  have hc : 2*(N:ℝ)+1 ≤ (16/l+3)*M := by
    rw [show 16/l = 2*(8/l) by ring]
    linarith only [hM, hk, hN]
  have hcard : ((grid w N o).card:ℝ) ≤ ((box N).card:ℝ) := by
    exact_mod_cast (show (grid w N o).card ≤ (box N).card from Finset.card_image_le)
  rw [← mul_pow]
  exact hcard.trans ((box_card_cast N).le.trans (pow_le_pow_left₀ (by positivity) hc 3))

theorem cover (hl : 0 < l) (hM : 1 ≤ M) (hw : 0 < (w:ℝ))
    (hw' : l*s ≤ 8*(w:ℝ)) (o : Site) :
    ∃ J : Finset Site, (J.card : ℝ) ≤ (16/l+3)^3 * M^3 ∧
      (∀ i : Site, (latticeRadius (i-o):ℝ) ≤ M*s → ∑ x ∈ J, weight w x i = 1) ∧
      ∀ x ∈ J, (latticeRadius (x-o):ℝ) ≤ M*s+w := by
  have hm : 0 ≤ M := by linarith
  let N := ⌊M*s/(w:ℝ)⌋₊ + 1
  have hN : (N:ℝ) ≤ M*s/w + 1 := by
    simp only [N, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have hN' : M*s < (w:ℝ)*N := by
    rw [mul_comm (w:ℝ), ← div_lt_iff₀ hw]
    simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (M*s/(w:ℝ))
  refine ⟨grid w N o, cost hl hM hw hw' hN o, fun i hi => sum_grid hw o i (hi.trans_lt hN'), ?_⟩
  intro x hx
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
  have hk' : (latticeRadius k:ℝ) ≤ N := by exact_mod_cast mem_box_iff_latticeRadius_le.mp hk
  rw [add_sub_cancel_left, radius_mul, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (hk'.trans hN) hw.le).trans_eq ?_
  rw [mul_add, mul_div_cancel₀ _ hw.ne', mul_one]

theorem local_support (hl' : l ≤ 1) (hw : 0 < (w:ℝ)) (hw' : 4*(w:ℝ) ≤ l*s)
    {o x i : Site} (hx : (latticeRadius (x-o):ℝ) ≤ M*s+w) (hi : weight w x i ≠ 0) :
    (latticeRadius (i-o):ℝ) ≤ (M+1)*s := by
  have h : (latticeRadius (i-x):ℝ) < w := lt_of_not_ge (fun he => hi (weight_zero hw x i he))
  have ht : (latticeRadius (i-o):ℝ) ≤ (latticeRadius (i-x):ℝ) + latticeRadius (x-o) := by
    exact_mod_cast radius_triangle i x o
  linarith [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) s)]

end StressTensor.Affine.Partition
end
