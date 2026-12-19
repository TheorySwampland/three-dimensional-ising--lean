module

public import UniqueCFT.Conformal.Radial.Cubic
import Mathlib.Tactic.Linarith

/-! A symmetric tensor with linear entries and zero divergence after
division by squared radius vanishes. The first contraction gives zero
on all three axes, and polarization then gives the required skew symmetry. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic

open QFTInfra.Foundation UniqueCFT UniqueCFT.Radial

theorem linear_zero (L : Fin 3 → Fin 3 → Point 2 →ₗ[ℝ] ℝ)
    (hs : ∀ i j x, L i j x = L j i x)
    (hd : ∀ x j, sqLength x * (∑ i, L i j (axis i)) = 2 * ∑ i, x i * L i j x) :
    ∀ i j x, L i j x = 0 := by
  have he (j k : Fin 3) : (∑ i, L i j (axis i)) = 2 * L k j (axis k) := by
    have h := hd (axis k) j
    rw [axis_sqLength, one_mul] at h
    simpa [axis, Pi.single_apply] using h
  have hz (j : Fin 3) : (∑ i, L i j (axis i)) = 0 := by
    have h₀ := he j 0
    have h₁ := he j 1
    have h₂ := he j 2
    rw [Fin.sum_univ_three] at h₀ h₁ h₂ ⊢
    linarith only [h₀, h₁, h₂]
  have hdiag (j k : Fin 3) : L k j (axis k) = 0 := by
    linarith only [he j k, hz j]
  have hskew (i j k : Fin 3) : L i j (axis k) + L k j (axis i) = 0 := by
    have h := hd (axis i + axis k) j
    rw [hz, mul_zero, eq_comm] at h
    have h' := (mul_eq_zero.mp h).resolve_left two_ne_zero
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] at h'
    have ha (k : Fin 3) (f : Fin 3 → ℝ) : (∑ l, axis k l * f l) = f k := axis_dot k f
    rw [ha _ (fun l => L l j (axis i + axis k)), ha _ (fun l => L l j (axis i + axis k))] at h'
    simpa only [map_add, hdiag, zero_add, add_zero] using h'
  have haxis (i j k : Fin 3) : L i j (axis k) = 0 := by
    linarith only [hskew i j k, hs k j (axis i), hskew j k i, hs i k (axis j),
      hskew k i j, hs j i (axis k)]
  intro i j x
  have decomp : (∑ k, x k • axis k) = x := by
    funext k
    simp [Finset.sum_apply, axis, Pi.single_apply]
  rw [← decomp, map_sum]
  simp only [map_smul, haxis, smul_zero, Finset.sum_const_zero]

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end
