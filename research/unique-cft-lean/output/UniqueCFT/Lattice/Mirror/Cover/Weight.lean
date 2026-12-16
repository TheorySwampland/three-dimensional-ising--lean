module

public import UniqueCFT.Lattice.Mirror.Cover.Band
public import UniqueCFT.Lattice.Wiring.Patch
import IsingI.Shell.Density

/-! The sliding infrared estimate converts a geometric bound on the
number of patches into a summable estimate for their mirror weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror.Cover

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit Wiring

/-- This comparison includes zero-radius patches with unit cost. -/
theorem exists_patch_ratio (ν : CriticalState) :
    ∃ A : ℝ, 0 < A ∧ ∀ s h r : ℕ, s ≤ h → 0 < h → h ≤ r →
      Real.sqrt (density ν r) ≤ A * Real.sqrt ((h : ℝ) / r) * patchScale ν s := by
  obtain ⟨B, hB, hb⟩ := IsingI.Shell.density_ratio ν
  let L := max 1 (Real.sqrt (density ν 1))
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨Real.sqrt B * L, mul_pos (Real.sqrt_pos.mpr hB) (one_pos.trans_le hL), ?_⟩
  intro s h r hs hh hr
  let t := max 1 s
  have ht : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hth : t ≤ h := max_le hh hs
  have ht' : Real.sqrt (density ν t) ≤ L * patchScale ν s := by
    rcases s.eq_zero_or_pos with rfl | hs'
    · simpa only [t, max_eq_left (by decide : 0 ≤ (1 : ℕ)), patchScale_zero, mul_one]
        using (show Real.sqrt (density ν 1) ≤ L from le_max_right _ _)
    · rw [patchScale_of_pos ν hs', show t = s from max_eq_right hs']
      exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hL
  have hd := Real.sqrt_le_sqrt (hb t r ht (hth.trans hr))
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hB.le] at hd
  refine hd.trans ?_
  calc
    _ ≤ Real.sqrt B * Real.sqrt ((h : ℝ) / r) * (L * patchScale ν s) := by
      apply mul_le_mul _ ht' (Real.sqrt_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hth) (by positivity))) (Real.sqrt_nonneg _)
    _ = _ := by ring

variable {ν : CriticalState} {M r h : ℕ} {i : Fin 3}

/-- The factor of h in the height cancels the factor of 1/h in the
number of patches, leaving the square root gain in h/r. -/
theorem band_weight (hh : 0 < h) (hr : h ≤ r)
    {A : ℝ} (hA : 0 < A)
    (hcomp : ∀ s h r : ℕ, s ≤ h → 0 < h → h ≤ r →
      Real.sqrt (density ν r) ≤ A * Real.sqrt ((h : ℝ) / r) * patchScale ν s)
    {P : Finset (Site × ℕ)}
    (hP : ∀ p ∈ P, Band r h i p.1 ∧ p.2 = h / M)
    (hcount : P.card * h ≤ bandConstant M * r) :
    (∑ p ∈ P, (p.1 i : ℝ) / patchScale ν p.2) * Real.sqrt (density ν r) ≤
      2 * bandConstant M * A * r * Real.sqrt ((h : ℝ) / r) := by
  have hw (p : Site × ℕ) (hp : p ∈ P) :
      (p.1 i : ℝ) / patchScale ν p.2 * Real.sqrt (density ν r) ≤
        2 * h * (A * Real.sqrt ((h : ℝ) / r)) := by
    obtain ⟨⟨_, hlo, hhi⟩, he⟩ := hP p hp
    have hu : (p.1 i : ℝ) ≤ 2 * h := by
      exact_mod_cast (show p.1 i ≤ 2 * (h : ℤ) by omega)
    have hs : p.2 ≤ h := by rw [he]; exact Nat.div_le_self _ _
    have hp' := patchScale_pos ν p.2
    rw [div_mul_eq_mul_div, div_le_iff₀ hp', mul_assoc]
    exact mul_le_mul hu (hcomp _ _ _ hs hh hr) (Real.sqrt_nonneg _) (by positivity)
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum hw).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcount' : (P.card : ℝ) * h ≤ (bandConstant M : ℝ) * r := by exact_mod_cast hcount
  linarith only [mul_le_mul_of_nonneg_right hcount'
    (show 0 ≤ 2 * A * Real.sqrt ((h : ℝ) / r) by positivity)]

end UniqueCFT.Mirror.Cover
end
