module

public import UniqueCFT.Lattice.Inner.Radial.Drop
public import UniqueCFT.Entropy.Inner.Radial.Integral
public import UniqueCFT.Lattice.Strip.Critical
import Mathlib.Tactic.Linarith

/-! The finite-arm estimate on the critical state. Subtracting the
perimeter contribution restores exactly the factor π at the first slope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Set Real QFTModel.Ising3D
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon

variable (ν : CriticalState) {n : ℕ} {q t p : ℝ}

theorem radial_integral_lower (hn : 2 ≤ n) (hp : p ∈ Ioc (0 : ℝ) 1) (ht : exp t < q)
    (he : ∀ θ, radialDrop ν n q t (turn n - θ) = radialDrop ν n q t θ) :
    sideFactor n * (straightLog (planeEntropy ν) t -
      residual ν (fun _ => 1) (side n q (exp t) / exp t) t) ≤
    2 * n * (exp t)^2 * (∫ θ in Ioo 0 (turn n), radialWeight n θ * radialDrop ν n q t θ) +
      8 * (n:ℝ)^p * cutSlope ν (baseMask p) t := by
  have h := planeStripEntropy ν
  have hm := powerCut_valid hp.1.le zero_lt_one
  have hw : IntegrableOn (fun θ => min (θ^p) 1 * fullProfile (planeEntropy ν) (exp t) θ)
      (Ioo 0 (π/2)) := by
    simpa only [powerCut,div_one] using integrable_fullProfile h.site hm (exp t)
  have hc := arc_lower h hn hp (exp_pos t)
    (div_nonneg (radial_side_pos hn ht).le (exp_pos t).le) hw
    (integrable_radialDrop ν n q t _) he (fun θ hθ =>
      capDrop_le_radialDrop ν hn ht ⟨hθ.1, hθ.2.trans_le
        ((half_le_self (turn_half hn).1.le).trans ((turn_half hn).2.trans (half_le_self pi_pos.le)))⟩)
  rw [radial_cap_mass] at hc
  rw [baseMask, cutSlope_profile ν hm]
  simpa only [powerCut,div_one] using hc

theorem radial_derivative_lower (hn : 2 ≤ n) (hp : p ∈ Ioc (0 : ℝ) 1) (ht : exp t < q)
    (he : ∀ θ, radialDrop ν n q t (turn n - θ) = radialDrop ν n q t θ) :
    π * straightLog (planeEntropy ν) t -
      8 * residual ν (fun _ => 1) (side n q (exp t) / exp t) t -
      8 * (n:ℝ)^p * cutSlope ν (baseMask p) t ≤
    2 * n * (exp t)^2 * (∫ θ in Ioo 0 (turn n), radialWeight n θ * radialDrop ν n q t θ) -
      (sideFactor n - π) * (straightLog (planeEntropy ν) t - pairLog (planeEntropy ν) t) := by
  have hj := (residual_bounds ν unitTest
    (div_nonneg (radial_side_pos hn ht).le (exp_pos t).le) t).1
  have hx : 0 ≤ pairLog (planeEntropy ν) t :=
    mul_nonneg (exp_pos t).le (planeStripGap_nonneg ν (mul_pos two_pos (exp_pos _)))
  linarith only [radial_integral_lower ν hn hp ht he,
    mul_le_mul_of_nonneg_right (sideFactor_bounds hn).2 hj,
    mul_nonneg (sub_nonneg.mpr (sideFactor_ge_pi hn)) hx]

end UniqueCFT.Selection.FiniteArm
end
