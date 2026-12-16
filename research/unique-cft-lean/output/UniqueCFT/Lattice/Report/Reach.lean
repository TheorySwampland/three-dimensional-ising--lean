module

public import UniqueCFT.Lattice.Report.Seam.Safety
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial budget for the exploration. A site on the wall can be
resolved in common or dropped from the agreement region. Dropping one
site creates at most 343 nearby candidates, with weight at most eight
times that of the lost site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Reach

open QFTModel.Ising3D Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open IsingI.Harnack (radius_triangle radius_symm)
open scoped Classical

def weight (k : ℕ) (z : Site) : ℝ := (2 : ℝ) ^ (k + 6) / 2 ^ latticeRadius z

def charge (k : ℕ) (J : Finset Site) (z : Site) : ℝ :=
  if safe J z 3 then 0 else weight k z

/-- J contains cells with a common report or pin. F contains cells
still free to reveal. The target reading is supported in box k. -/
def budget (k : ℕ) (J F : Finset Site) : ℝ :=
  (if box (k+5) ⊆ J then 0 else 2) + ∑ z ∈ F, charge k J z

variable {k : ℕ} {z y : Site} {J F : Finset Site}

theorem weight_pos (k : ℕ) (z : Site) : 0 < weight k z := by unfold weight; positivity

theorem charge_nonneg (k : ℕ) (J : Finset Site) (z : Site) : 0 ≤ charge k J z := by
  unfold charge
  split
  · exact le_rfl
  · exact (weight_pos _ _).le

theorem budget_nonneg (k : ℕ) (J F : Finset Site) : 0 ≤ budget k J F :=
  add_nonneg (by split <;> norm_num) (Finset.sum_nonneg fun _ _ => charge_nonneg _ _ _)

theorem guard (h : ¬ box (k+5) ⊆ J) (F : Finset Site) : 2 ≤ budget k J F := by
  rw [budget, ite_eq_right h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => charge_nonneg _ _ _)

theorem weight_near (k : ℕ) (h : latticeRadius (y-z) ≤ 3) :
    weight k y ≤ 8 * weight k z := by
  have ht := radius_triangle z y 0
  rw [sub_zero, sub_zero, radius_symm z y] at ht
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show latticeRadius z ≤ latticeRadius y + 3 by omega)
  rw [pow_add] at hpow
  rw [weight, weight, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (2 : ℝ) ^ (k+6))).trans_eq
    (by ring)

theorem weight_large (h : z ∈ box (k+5)) : 2 ≤ weight k z := by
  have hz := mem_box_iff_latticeRadius_le.mp h
  have ht := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hz
  rw [weight, le_div_iff₀ (by positivity), show k+6 = (k+5)+1 from rfl, pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_right ht (by norm_num)

theorem resolve (k : ℕ) (hz : z ∈ F) (hw : z ∈ wall J) :
    budget k J F = budget k J (F.erase z) + weight k z := by
  have he : charge k J z = weight k z := ite_eq_right (mem_wall.mp hw).2.2
  rw [budget, budget, add_assoc, ← he, Finset.sum_erase_add _ _ hz]

private theorem charge_erase (k : ℕ) (J : Finset Site) (y z : Site) :
    charge k (J.erase z) y ≤ charge k J y +
      if latticeRadius (y-z) ≤ 3 then 8 * weight k z else 0 := by
  by_cases hn : latticeRadius (y-z) ≤ 3
  · rw [ite_eq_left hn]
    apply le_add_of_nonneg_of_le (charge_nonneg _ _ _)
    unfold charge
    split
    · exact mul_nonneg (by norm_num) (weight_pos k z).le
    · exact weight_near k hn
  rw [ite_eq_right hn, add_zero]
  by_cases hy : safe J y 3
  · have hy' : safe (J.erase z) y 3 := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨?_, hy i hi⟩
      rintro rfl
      exact hn (by rwa [radius_symm])
    simp only [charge, ite_eq_left hy, ite_eq_left hy', le_refl]
  · unfold charge
    rw [ite_eq_right hy]
    split
    · exact (weight_pos _ _).le
    · exact le_rfl

private theorem near_card (F : Finset Site) (z : Site) :
    ((F.filter (fun y => latticeRadius (y-z) ≤ 3)).card : ℝ) ≤ 343 := by
  have hc : (F.filter (fun y => latticeRadius (y-z) ≤ 3)).card ≤ (box 3).card :=
    Finset.card_le_card_of_injOn (fun y => y-z)
      (fun _ h => mem_box_iff_latticeRadius_le.mpr (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ h => sub_left_inj.mp h)
  exact (Nat.cast_le.mpr hc).trans ((box_card_cast 3).le.trans (by norm_num))

/-- Dropping one cell cannot cost more than a fixed multiple of its
weight. All previously exposed hard records remain common. -/
theorem drop (k : ℕ) (J F : Finset Site) (z : Site) :
    budget k (J.erase z) F ≤ budget k J F + 4096 * weight k z := by
  have hw := weight_pos k z
  have hguard : (if box (k+5) ⊆ J.erase z then (0 : ℝ) else 2) ≤
      (if box (k+5) ⊆ J then (0 : ℝ) else 2) + weight k z := by
    split_ifs with h₁ h₂ h₃
    · exact le_add_of_nonneg_right hw.le
    · linarith only [hw]
    · have hz : z ∈ box (k+5) := by
        by_contra hh
        exact h₁ (fun i hi => Finset.mem_erase.mpr ⟨fun he => hh (he ▸ hi), h₃ hi⟩)
      simpa only [zero_add] using weight_large hz
    · exact le_add_of_nonneg_right hw.le
  have hs := Finset.sum_le_sum (s := F) fun y _ => charge_erase k J y z
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hs
  have hc := mul_le_mul_of_nonneg_right (near_card F z)
    (by positivity : 0 ≤ 8 * weight k z)
  unfold budget
  linarith only [hguard, hs, hc, hw]

end UniqueCFT.Report.Reach
end
