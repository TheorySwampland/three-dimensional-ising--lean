module

public import UniqueCFT.Lattice.Signed.Window
public import UniqueCFT.Lattice.Fusion.Leg.Regular
import NonzeroQFT.Magnetization
import Mathlib.Tactic.Ring

/-! Positive Ising fields representing compact test functions. The exact
readout on any finite window containing the support is a single linear
functional of the spins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius rawMagnetization_apply_eq_tsum)

variable (ν : CriticalState) (p : NormalizationTest) {f : RealTest} {n : ℕ}
    {l r : ℝ} {i : Site} {D : Finset Site}

/-- The physical coefficient on an original, uncontracted site. -/
def dose (ν : CriticalState) (p : NormalizationTest) (n : ℕ) (f : RealTest) (i : Site) : ℝ :=
  ((n : ℝ)⁻¹)^3 / normalization ν p ((n : ℝ)⁻¹) * f (latticePoint (n : ℝ)⁻¹ i)

theorem dose_nonneg (hf : Mixing.WindowTest l r f) (n : ℕ) (i : Site) :
    0 ≤ dose ν p n f i := by
  have hz : 0 ≤ normalization ν p (n : ℝ)⁻¹ := Real.sqrt_nonneg _
  exact mul_nonneg (div_nonneg (by positivity) hz) (hf.2.1 _)

omit ν p in
theorem test_on (hf : Mixing.WindowTest l r f) (hn : 0 < n)
    (hi : f (latticePoint (n : ℝ)⁻¹ i) ≠ 0) :
    l * n < (latticeRadius i : ℝ) ∧ (latticeRadius i : ℝ) < r * n := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hl,hr⟩ := hf.2.2 (subset_tsupport _ hi)
  rw [scaled_norm (inv_pos.mpr hp),← div_eq_inv_mul] at hl hr
  exact ⟨(lt_div_iff₀ hp).mp hl,(div_lt_iff₀ hp).mp hr⟩

theorem dose_on (hf : Mixing.WindowTest l r f) (hn : 0 < n) (hi : dose ν p n f i ≠ 0) :
    l * n < (latticeRadius i : ℝ) ∧ (latticeRadius i : ℝ) < r * n :=
  test_on hf hn (right_ne_zero_of_mul hi)

theorem dose_out (hf : Mixing.WindowTest l r f) (hn : 0 < n)
    (hi : ¬(l * n < (latticeRadius i : ℝ) ∧ (latticeRadius i : ℝ) < r * n)) :
    dose ν p n f i = 0 :=
  not_ne_iff.mp fun he => hi (dose_on ν p hf hn he)

/-- No contribution is lost by restricting the field to D. -/
theorem dose_linear (hf : Mixing.WindowTest l r f) (hn : 0 < n)
    (hD : ∀ i : Site, l * n < (latticeRadius i : ℝ) → (latticeRadius i : ℝ) < r * n → i ∈ D)
    (σ : SpinConfiguration) :
    (∑ i ∈ D, dose ν p n f i * spinValue σ i) =
      normalizedMagnetization ν p (n : ℝ)⁻¹ σ f := by
  let a := (n : ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr hn)
  change _ = (normalization ν p a)⁻¹ * rawMagnetization a σ f
  have he : rawMagnetization a σ f = ∑' i, a^3 * spinValue σ i * f (latticePoint a i) :=
    rawMagnetization_apply_eq_tsum ha σ f
  rw [he,tsum_eq_sum (s := D)]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold dose a; ring
  · intro i hi
    have hz : f (latticePoint a i) = 0 := by
      by_contra hx
      exact hi ((test_on hf hn hx).elim (hD i))
    rw [hz,mul_zero]

end UniqueCFT.Fusion
end
