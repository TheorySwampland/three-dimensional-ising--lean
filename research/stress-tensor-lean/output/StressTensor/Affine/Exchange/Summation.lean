module

public import StressTensor.Affine.Exchange.Input
import UniqueCFT.Lattice.Report.Arc.Separation.Summable
import Mathlib.Analysis.PSeries

/-! Summation on the two distinct displacement meshes. Integrating over
the independent fine offsets costs at most the number of sites of a
coarse cell. There is no such factor in a precision change. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D
open UniqueCFT.Report.Response.Block (Index cell_subset cell_card sum_by_index)
open UniqueCFT.Report.Seam (radius_mul)
open UniqueCFT.Report.Arc.Separation (lattice_sum)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

def Mode.mass (m : Mode) (t : ℕ) : ℝ := match m with
  | .grid => (t:ℝ)^3
  | .upgrade => 1

def distance (m : Mode) (t : ℕ) (i : Site) := ‖offset t (m.step t • i) 0‖

def latticeMass := 32 * ∑' i : Site, (1:ℝ)/(1+(latticeRadius i:ℝ))^5

def radiusMass := ∑' n : ℕ, (1:ℝ)/((n+1:ℕ):ℝ)^2

variable {t : ℕ}

theorem Mode.mass_nonneg (m : Mode) (t : ℕ) : 0 ≤ m.mass t := by
  cases m <;> simp only [mass] <;> positivity

theorem Mode.step_pos (m : Mode) (ht : 0 < t) : 0 < m.step t := by
  cases m
  · exact one_pos
  · exact ht

theorem site_multiple_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun i : Site => n • i) := by
  intro i j e
  funext a
  have he := congrFun e a
  simp only [Pi.smul_apply, nsmul_eq_mul] at he
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0) he

theorem distance_eq (m : Mode) (ht : 0 < t) (i : Site) :
    distance m t i = (latticeRadius (m.step t • i) : ℝ)/t := by
  rw [distance, offset, sub_zero, Unit.norm_location (by positivity)]

theorem distance_nonneg (m : Mode) (t : ℕ) (i : Site) : 0 ≤ distance m t i :=
  norm_nonneg _

theorem latticeMass_nonneg : 0 ≤ latticeMass :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

theorem radiusMass_nonneg : 0 ≤ radiusMass := tsum_nonneg fun _ => by positivity

theorem radius_sum (N : ℕ) :
    ∑ n ∈ Finset.range N, (1:ℝ)/((n+1:ℕ):ℝ)^2 ≤ radiusMass :=
  ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))).sum_le_tsum _
    (fun _ _ => by positivity)

private theorem offset_lower (ht : 0 < t) (k : Index t) (i : Site) :
    1+(latticeRadius i:ℝ) ≤ 2 * (1 + distance .grid t (k.val + t • i)) := by
  have he := IsingI.Harnack.radius_triangle (k.val + t • i) 0 k.val
  rw [add_sub_cancel_left, sub_zero, IsingI.Harnack.radius_symm 0 k.val, sub_zero,
    radius_mul] at he
  have hk := mem_box_iff_latticeRadius_le.mp (cell_subset _ k.property)
  have hl : (t:ℝ)*(latticeRadius i:ℝ) ≤ (latticeRadius (k.val + t • i) : ℝ) + t := by
    exact_mod_cast he.trans (Nat.add_le_add_left hk _)
  rw [distance_eq _ ht, Mode.step, one_smul]
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) (latticeRadius (k.val + t • i))]

private theorem offset_le (ht : 0 < t) (k : Index t) (i : Site) :
    1/(1 + distance .grid t (k.val + t • i))^5 ≤ 32 * (1/(1+(latticeRadius i:ℝ))^5) := by
  have hp := distance_nonneg .grid t (k.val + t • i)
  have he := pow_le_pow_left₀ (by positivity) (offset_lower ht k i) 5
  rw [mul_pow, show (2:ℝ)^5 = 32 by norm_num] at he
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact he

theorem distance_sum (m : Mode) (ht : 0 < t) (S : Finset Site) :
    ∑ i ∈ S, 1 / (1 + distance m t i)^5 ≤ latticeMass * m.mass t := by
  cases m with
  | upgrade =>
    have he (i : Site) : distance .upgrade t i = (latticeRadius i:ℝ) := by
      rw [distance_eq _ ht, Mode.step, radius_mul, Nat.cast_mul, mul_div_cancel_left₀ _
        (by exact_mod_cast ht.ne' : (t:ℝ) ≠ 0)]
    simp only [he, Mode.mass, mul_one, latticeMass]
    apply (lattice_sum.sum_le_tsum S (fun _ _ => by positivity)).trans
    exact le_mul_of_one_le_left (tsum_nonneg fun _ => by positivity) (by norm_num)
  | grid =>
    let g (i : Site) := 1 / (1 + distance .grid t i)^5
    have hp (i) : 0 ≤ g i := by
      have := distance_nonneg .grid t i
      unfold g
      positivity
    have hs (k : Index t) : Summable (fun i : Site => g (k.val + t • i)) :=
      Summable.of_nonneg_of_le (fun i => hp _) (offset_le ht k) (lattice_sum.mul_left 32)
    obtain ⟨hg, he⟩ := sum_by_index ht hs
    refine (hg.sum_le_tsum S (fun i _ => hp i)).trans (he.trans_le ?_)
    have hu (k : Index t) : (∑' i : Site, g (k.val + t • i)) ≤ latticeMass :=
      ((hs k).tsum_le_tsum (offset_le ht k) (lattice_sum.mul_left 32)).trans_eq
        tsum_mul_left
    apply (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hu k)).trans_eq
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, cell_card, nsmul_eq_mul,
      Nat.cast_pow, mul_comm, Mode.mass]

end StressTensor.Affine.Exchange
end
