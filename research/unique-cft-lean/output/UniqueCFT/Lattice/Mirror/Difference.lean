module

public import UniqueCFT.Lattice.Mirror.DifferenceStep
public import IsingI.BoxHit.Definition
import IsingI.Record.Basic

/-!
# Mirror gain for the critical two-point function

Along a ray starting at height |a-b|, the sum of the successive
two-step bounds through height a+b is exactly proportional to a*b.
An axial mean estimate changes the comparison scale to the density
of the prescribed box, even for microscopic separations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit

variable (ν : CriticalState) {k : ℕ}

theorem correlationLine_segment (hk : 0 < k) (i : Fin 3) (z : Site)
    (hd : 24 * k ≤ latticeRadius z) (m : ℕ) :
    (k : ℝ)^2 * (spinCorrelation ν z -
      correlationLine ν i z (((z i).natAbs : ℤ) + 2 * m)) ≤
      ((m : ℝ) * ((z i).natAbs + (m : ℝ))) * axialCorrelation ν k := by
  have h₀ : correlationLine ν i z ((z i).natAbs : ℤ) = spinCorrelation ν z := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 (z i) with h | h
    · simp [correlationLine, abs_of_nonneg h]
    · rw [abs_of_nonpos h, correlationLine_even]
      simp [correlationLine]
  induction m with
  | zero => simp only [Nat.cast_zero, mul_zero, add_zero, h₀, sub_self, zero_mul, le_refl]
  | succ m ih =>
    have h := correlationLine_drop ν i z hk hd
      (show (z i).natAbs ≤ (z i).natAbs + 2 * m by omega)
    push_cast at h ih ⊢
    rw [show |z i| + 2 * ((m : ℤ) + 1) = |z i| + 2 * m + 2 by ring]
    linarith only [ih, h]

/-- A scale-k form, uniform in the heights on the positive side of the
mirror. There is no restriction on the two transverse coordinates. -/
theorem mirror_difference_axial (hk : 0 < k) (i : Fin 3) (x y : Site)
    (hx : 0 < x i) (hy : 0 < y i) (hd : 24 * k ≤ latticeRadius (y - x)) :
    (k : ℝ)^2 * (spinCorrelation ν (y - x) - spinCorrelation ν (reflectSite i y - x)) ≤
      (x i : ℝ) * (y i : ℝ) * axialCorrelation ν k := by
  let m := (min (x i) (y i)).toNat
  have he : (((y - x) i).natAbs : ℤ) + 2 * m = x i + y i := by
    simp only [Pi.sub_apply, m]
    omega
  have hp : (m : ℝ) * (((y - x) i).natAbs + (m : ℝ)) = (x i : ℝ) * (y i : ℝ) := by
    have h₁ : ((m : ℤ) = x i ∧ (((y - x) i).natAbs : ℤ) + m = y i) ∨
        ((m : ℤ) = y i ∧ (((y - x) i).natAbs : ℤ) + m = x i) := by
      simp only [Pi.sub_apply, m]
      omega
    rcases h₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_add] using
        congrArg (Int.cast : ℤ → ℝ) (congrArg₂ (· * ·) ha hb)
    · rw [mul_comm (x i : ℝ)]
      simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_add] using
        congrArg (Int.cast : ℤ → ℝ) (congrArg₂ (· * ·) ha hb)
  have hs : correlationLine ν i (y - x) (x i + y i) =
      spinCorrelation ν (reflectSite i y - x) := by
    rw [← correlationLine_even]
    apply congrArg (spinCorrelation ν)
    funext j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self, Pi.sub_apply, reflectSite_apply]
      omega
    · simp [h, reflectSite_apply]
  have h := correlationLine_segment ν hk i (y - x) hd m
  rw [he, hp, hs] at h
  exact h

private theorem difference_scale (i : Fin 3) (x y : Site) (hx : 0 < x i) (hy : 0 < y i)
    (hk : 0 < k) (hd : k ≤ latticeRadius (y - x))
    (hs : k = 1 ∨ 24 * k ≤ latticeRadius (y - x)) :
    (k : ℝ)^2 * (spinCorrelation ν (y - x) - spinCorrelation ν (reflectSite i y - x)) ≤
      (x i : ℝ) * (y i : ℝ) * axialCorrelation ν k := by
  rcases hs with rfl | h
  · rw [Nat.cast_one, one_pow, one_mul]
    have hx' : 1 ≤ (x i : ℝ) := by exact_mod_cast (show 1 ≤ x i by omega)
    have hy' : 1 ≤ (y i : ℝ) := by exact_mod_cast (show 1 ≤ y i by omega)
    refine (sub_le_self _ (ν.spinCorrelation_nonneg _)).trans ?_
    refine ((ν.selectionMMS.upper _).trans (ν.axial_antitone hd)).trans ?_
    exact le_mul_of_one_le_left (ν.spinCorrelation_nonneg _) (one_le_mul_of_one_le_of_one_le hx' hy')
  · exact mirror_difference_axial ν hk i x y hx hy h

/-- The reflected difference gains both height factors on the full
lattice, with a constant independent of the critical state and scale. -/
theorem mirror_difference (r : ℕ) (hr : 0 < r) (i : Fin 3) (x y : Site)
    (hx : 0 < x i) (hy : 0 < y i) (hd : r ≤ 2 * latticeRadius (y - x)) :
    spinCorrelation ν (y - x) - spinCorrelation ν (reflectSite i y - x) ≤
      (27 * 96 ^ 5 : ℝ) * density ν r * (x i : ℝ) * (y i : ℝ) / (r : ℝ)^2 := by
  let k := max 1 (r / 48)
  have hk : 0 < k := by dsimp [k]; omega
  have hkr : k ≤ r := by dsimp [k]; omega
  have hrk : (r : ℝ) ≤ 96 * (k : ℝ) := by
    exact_mod_cast (show r ≤ 96 * k by dsimp [k]; omega)
  have h := difference_scale ν i x y hx hy hk (by dsimp [k]; omega) (by dsimp [k]; omega)
  have ha : axialCorrelation ν k ≤ 27 * boxSusceptibility ν r / (k : ℝ)^3 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (ν.selectionMMS.axial_cube_le k hk).trans
      (mul_le_mul_of_nonneg_left (IsingI.Record.susceptibility_mono ν hkr) (by norm_num))
  have hx' : 0 < (x i : ℝ) := Int.cast_pos.mpr hx
  have hy' : 0 < (y i : ℝ) := Int.cast_pos.mpr hy
  have hχ := ν.boxSusceptibility_pos r
  calc
    _ ≤ (x i : ℝ) * (y i : ℝ) * axialCorrelation ν k / (k : ℝ)^2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact h
    _ ≤ (x i : ℝ) * (y i : ℝ) *
        (27 * boxSusceptibility ν r / (k : ℝ)^3) / (k : ℝ)^2 := by gcongr
    _ = 27 * boxSusceptibility ν r * (x i : ℝ) * (y i : ℝ) / (k : ℝ)^5 := by
      field_simp
    _ ≤ 27 * boxSusceptibility ν r * (x i : ℝ) * (y i : ℝ) / ((r : ℝ) / 96)^5 := by
      gcongr
      linarith only [hrk]
    _ = _ := by
      unfold density
      field_simp

theorem exists_mirror_difference :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ), 0 < r → ∀ (i : Fin 3) (x y : Site),
      0 < x i → 0 < y i → r ≤ 2 * latticeRadius (y - x) →
      spinCorrelation ν (y - x) - spinCorrelation ν (reflectSite i y - x) ≤
        C * density ν r * (x i : ℝ) * (y i : ℝ) / (r : ℝ)^2 :=
  ⟨27 * 96 ^ 5, by positivity, mirror_difference ν⟩

end UniqueCFT.Mirror

end
