module

public import IsingI.Harnack.Window
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio

/-! Scale comparisons used in the finite graph. The lower comparison
for the density exactly offsets the squared distance weight of the
selected peak. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open IsingI.BoxHit

theorem density_scale (ν : CriticalState) :
    ∃ K : ℝ, 0 < K ∧ ∀ s r : ℕ, 0 < s → s ≤ r →
      (s : ℝ)^2 * density ν s ≤ K * ((r : ℝ)^2 * density ν r) := by
  obtain ⟨K, hK, h⟩ :=
    ν.hasEnergyBound.exists_susceptibility_linear_ratio ν.selectionMMS
  refine ⟨K, hK, ?_⟩
  intro s r hs hsr
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (hs.trans_le hsr)
  unfold density
  convert h s r hs hsr using 1 <;> field_simp

theorem outside_upper (ν : CriticalState) (T : Finset Site) {i j : Site} {r : ℕ}
    (hr : 0 < r) (hd : r ≤ latticeRadius (j-i)) :
    G T i j ≤ 27 * density ν r := by
  refine (G_le_spinCorrelation ν T i j).trans ((ν.selectionMMS.upper _).trans
    ((ν.selectionMMS.antitone hd).trans ?_))
  rw [density, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  exact ν.selectionMMS.axial_cube_le r hr

/-- The unit-density convention also covers a separator at radius zero. -/
theorem sphere_upper (ν : CriticalState) (T : Finset Site) {i j : Site} {s : ℕ}
    (hd : latticeRadius (j-i) = s) :
    G T i j ≤ 27 * density ν (max 1 s) := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · rw [hs]
    have h : spinCorrelation ν (j-i) ≤ boxSusceptibility ν 1 :=
      Finset.single_le_sum (fun x _ => ν.spinCorrelation_nonneg x)
        (mem_box_iff_latticeRadius_le.mpr (by omega : latticeRadius (j-i) ≤ 1))
    refine (G_le_spinCorrelation ν T i j).trans (h.trans ?_)
    simp only [density, max_eq_left (by decide : 0 ≤ (1 : ℕ)), Nat.cast_one, one_pow, div_one]
    exact le_mul_of_one_le_left (ν.boxSusceptibility_pos 1).le (by norm_num : (1 : ℝ) ≤ 27)
  · rw [max_eq_right hs]
    exact outside_upper ν T hs hd.ge

/-- The constants in the gain and in the propagation depend on the
fixed comparisons only. In particular no inverse power of the smaller
radius is left in the result. -/
theorem combine {R S c p q M X Y K : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hp : 0 < p) (hX : 0 ≤ X)
    (hg : R^2 * Y ≤ 9 * S^2 * M)
    (ht : c^3 * p * M ≤ 128 * 27^3 * q * X)
    (hs : S^2 * q ≤ K * (R^2 * p)) :
    Y ≤ (9 * 128 * 27^3 * K / c^3) * X := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < R^2 * p by positivity)).mp
  linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ c^3 * p by positivity),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ 9 * S^2 by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 9 * 128 * 27^3 * X by positivity)]

end IsingI.Harnack
end
