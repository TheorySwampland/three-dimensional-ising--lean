module

public import IsingI.Interior.Definition
public import IsingI.Harnack.Basic

/-! Absorbing the wired correlations in the separator estimates. -/

@[expose] public section
noncomputable section
namespace IsingI.WireBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open BoxHit

/-- A single small endpoint on the shell suffices, with slack in the
choice of the shell threshold. -/
theorem absorb_single {u m D : ℝ} (hu : 0 < u) (hm : 0 ≤ m)
    (h : 16 * u ^ 2 * m ≤ 2 * u * (D + u * m)) : u * m ≤ D := by
  apply le_of_mul_le_mul_left _ hu
  nlinarith only [h, mul_nonneg (sq_nonneg u) hm]

/-- The second endpoint need not be small on the first shell. A putative
violation forces smallness there since the two-point function is at most one. -/
theorem absorb_double {u g B : ℝ} (hu : 0 < u) (hg' : g ≤ 1) (hB : 0 ≤ B)
    (h : 16 * u ^ 2 * g ≤ 2 * (u + g * B) * (B + g * u)) : u * g ≤ B := by
  by_contra! hlt
  have hgp : 0 < g := pos_of_mul_pos_right (hB.trans_lt hlt) hu.le
  have hBu : B ≤ u := hlt.le.trans (mul_le_of_le_one_right hu.le hg')
  have h₁ : u + g * B ≤ 2 * u := by
    linarith only [(mul_le_of_le_one_left hB hg').trans hBu]
  have h₂ : B + g * u ≤ 2 * (g * u) := by linarith only [hlt]
  have h₃ : 2 * (u + g * B) * (B + g * u) ≤ 2 * (2 * u) * (2 * (g * u)) := by
    gcongr
  nlinarith only [h, h₃, mul_pos (sq_pos_of_pos hu) hgp]

theorem density_pos (ν : CriticalState) {r : ℕ} (hr : 0 < r) : 0 < density ν r :=
  div_pos (ν.boxSusceptibility_pos r) (by positivity)

/-- The shell can be a fixed large multiple of the original box. Comparing
volumes alone suffices to put the estimate in the original units. -/
theorem root_density_le (ν : CriticalState) {r s k : ℕ} (hr : 0 < r)
    (hrs : r ≤ s) (hsk : s ≤ k * r) :
    Real.sqrt (density ν r) ≤ (k : ℝ)^2 * Real.sqrt (density ν s) := by
  have hs := hr.trans_le hrs
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun he => by simp [he, hs.ne'] at hsk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkr : (s : ℝ) ≤ (k : ℝ) * r := by exact_mod_cast hsk
  have hχ : boxSusceptibility ν r ≤ boxSusceptibility ν s :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hx => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans hrs))
      (fun x _ _ => ν.spinCorrelation_nonneg x)
  have hden : density ν r ≤ (k : ℝ)^3 * density ν s := by
    unfold density
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ boxSusceptibility ν s * ((k : ℝ) * r)^3 := by
        have := ν.boxSusceptibility_pos s
        gcongr
      _ = _ := by ring
  have hq := density_pos ν hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (density_pos ν hr).le, mul_pow, Real.sq_sqrt hq.le, ← pow_mul]
  exact hden.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk' (by decide)) hq.le)

end IsingI.WireBound
end
