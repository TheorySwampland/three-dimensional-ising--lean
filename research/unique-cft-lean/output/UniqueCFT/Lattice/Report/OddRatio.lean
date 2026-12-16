module

public import UniqueCFT.Lattice.Report.DualOrbit
import Mathlib.Tactic.Linarith

/-! Odd block ratios partition each coarse cell into complete fine
cells, including every auxiliary letter in the inactive margin. Two
such ratios with irrational logarithmic ratio can be arbitrarily large. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter Response.Block
open scoped Classical

variable {s n : ℕ} {x i z : Site}

theorem Seam.nested (h : Odd n) (hi : i ∈ Seam.cell n z) (hx : x ∈ Seam.cell s i) :
    x ∈ Seam.cell (s*n) z := by
  apply Seam.mem_cell.mpr
  intro j
  have h₁ := Seam.mem_cell.mp hi j
  have h₂ := Seam.mem_cell.mp hx j
  simp only [Pi.sub_apply, Pi.smul_apply] at h₁ h₂ ⊢
  simp only [nsmul_eq_mul, Nat.cast_mul] at h₁ h₂ ⊢
  have h₃ : -(n:ℤ) + 1 ≤ 2*(i j - n * z j) ∧ 2*(i j - n * z j) ≤ (n:ℤ) - 1 := by
    obtain ⟨k,hk⟩ := h
    omega
  have h₄ := mul_le_mul_of_nonneg_left h₃.1 (Int.natCast_nonneg s)
  have h₅ := mul_le_mul_of_nonneg_left h₃.2 (Int.natCast_nonneg s)
  constructor <;> linarith only [h₂.1,h₂.2,h₄,h₅]

theorem nested_owner (h : Odd n) (hs : 0 < s) (hn : 0 < n) (x : Site) :
    owner (s*n) x = owner n (owner s x) :=
  owner_eq (Nat.mul_pos hs hn) (Seam.nested h (owner_mem hn _) (owner_mem hs _))

theorem partition_cell (h : Odd n) (hs : 0 < s) (hn : 0 < n) (z : Site) :
    (Seam.cell n z).biUnion (Seam.cell s) = Seam.cell (s*n) z := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact Seam.nested h hi hx
  · intro hx
    have he := (nested_owner h hs hn x).symm.trans (owner_eq (Nat.mul_pos hs hn) hx)
    exact ⟨owner s x,he ▸ owner_mem hn _,owner_mem hs _⟩

theorem irrational_log_three_div_log_five : Irrational (Real.log 3 / Real.log 5) := by
  apply irrational_log_ratio (b := 3) (d := 5) (by norm_num) (by norm_num)
  intro u v hu _ he
  have h : (3:ℕ)^u = 5^v := by exact_mod_cast he
  have hd : 3 ∣ (5:ℕ)^v := h ▸ dvd_pow_self 3 hu.ne'
  exact (by decide : ¬3 ∣ (5:ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)

theorem exists_odd_incommensurable (N : ℕ) :
    ∃ n m : ℕ, N ≤ n ∧ N ≤ m ∧ 1 < n ∧ 1 < m ∧ Odd n ∧ Odd m ∧
      Irrational (Real.log n / Real.log m) := by
  have ht : Tendsto (fun k : ℕ => (3:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hu : Tendsto (fun k : ℕ => (5:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨k,hk,h₁,h₂,h₃,h₄⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually_ge_atTop N).and ((hu.eventually_ge_atTop N).and
      ((ht.eventually (eventually_gt_atTop 1)).and (hu.eventually (eventually_gt_atTop 1)))))).exists
  refine ⟨3^k,5^k,h₁,h₂,h₃,h₄,(show Odd (3:ℕ) from ⟨1,rfl⟩).pow,
    (show Odd (5:ℕ) from ⟨2,rfl⟩).pow,?_⟩
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,Real.log_pow,Real.log_pow,
    mul_div_mul_left _ _ (by positivity : (k:ℝ) ≠ 0)]
  exact irrational_log_three_div_log_five

end UniqueCFT.Report
end
