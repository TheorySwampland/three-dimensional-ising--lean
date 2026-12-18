module

public import StressTensor.Affine.Partition.Packing
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Summing distance weights after localization. The reference point
can be chosen after the finite collection of centres. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Partition

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

def sumConstant : ℝ := 1 + ∑' k : ℕ, ((k:ℝ)^3)⁻¹

theorem sumConstant_pos : 0 < sumConstant :=
  add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun _ => by positivity)

private theorem split_decay {r k L N : ℝ} (hr : 0 ≤ r) (hk : 0 < k) (hu : k ≤ 1+r)
    (hL : 0 ≤ L) (hN : 0 ≤ N) :
    (1+L+r)^(-(N+6)) ≤ (1+L)^(-N) * (k^6)⁻¹ := by
  rw [neg_add, Real.rpow_add (by positivity)]
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity)
    (le_add_of_nonneg_right hr) (neg_nonpos.mpr hN)) ?_ (by positivity) (by positivity)
  refine (Real.rpow_le_rpow_of_nonpos hk (by linarith : k ≤ 1+L+r)
    (by norm_num : -(6:ℝ) ≤ 0)).trans_eq ?_
  rw [Real.rpow_neg hk.le]
  norm_num

variable {J : Finset Site} {s : ℕ} {C : ℝ}

theorem Packed.sum (h : Packed J s C) (hs : 0 < s) (hc : 0 ≤ C)
    (o : Site) {L N : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N) :
    (∑ z ∈ J, (1+L+(latticeRadius (z-o):ℝ)/s)^(-(N+6))) ≤
      (C*sumConstant)*(1+L)^(-N) := by
  let r (z : Site) : ℝ := (latticeRadius (z-o):ℝ)/s
  let f (z : Site) : ℕ := ⌊r z⌋₊+1
  let T := J.image f
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hr (z) : 0 ≤ r z := by dsimp [r]; positivity
  have hm (z) (hz : z ∈ J) : f z ∈ T := Finset.mem_image_of_mem f hz
  have hf (z) : r z < f z ∧ (f z:ℝ) ≤ 1+r z := by
    simp only [f, Nat.cast_add, Nat.cast_one]
    exact ⟨Nat.lt_floor_add_one _, by linarith [Nat.floor_le (hr z)]⟩
  have hb (k : ℕ) (hk : k ∈ T) :
      (∑ z ∈ J with f z = k, (1+L+r z)^(-(N+6))) ≤
        (C*(1+L)^(-N))*((k:ℝ)^3)⁻¹ := by
    have hk' : 1 ≤ (k:ℝ) := by
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hk
      exact_mod_cast (show 1 ≤ f z by simp [f])
    have hk'' := zero_lt_one.trans_le hk'
    let S := J.filter fun z => f z = k
    have hsub : S ⊆ J.filter fun z => (latticeRadius (z-o):ℝ) ≤ k*(s:ℝ) := by
      intro z hz
      obtain ⟨hz',he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hz', (div_le_iff₀ hs').mp
        ((hf z).1.le.trans_eq (congrArg Nat.cast he))⟩
    have hcard : (S.card:ℝ) ≤ C*(k:ℝ)^3 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h o k hk')
    calc
      _ ≤ ∑ _z ∈ S, (1+L)^(-N) * ((k:ℝ)^6)⁻¹ := by
        refine Finset.sum_le_sum fun z hz => split_decay (hr z) hk'' ?_ hL hN
        rw [← (Finset.mem_filter.mp hz).2]
        exact (hf z).2
      _ ≤ C*(k:ℝ)^3*((1+L)^(-N) * ((k:ℝ)^6)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp
  have hp : (∑ k ∈ T, ((k:ℝ)^3)⁻¹) ≤ sumConstant :=
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)).sum_le_tsum T (fun _ _ => by positivity)).trans (le_add_of_nonneg_left one_pos.le)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum, mul_right_comm C sumConstant]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

end StressTensor.Affine.Partition
end
