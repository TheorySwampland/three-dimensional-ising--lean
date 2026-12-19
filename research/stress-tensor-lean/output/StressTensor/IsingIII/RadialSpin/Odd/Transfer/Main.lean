module

public import StressTensor.IsingIII.RadialSpin.Odd.Transfer.Weight
import StressTensor.IsingIII.RadialSpin.Odd.Functional.Basic
import Mathlib.Tactic.Ring

/-! The first moment has one further inverse power of the radius.
Changing center subtracts the translation times the constant moment.
Antisymmetrizing gives the corresponding rotation about that center. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d R r s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {u : Space μ} {J : Field μ} {χ : RealTest}

private theorem moment_affine (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ)
    (hc : HasCompactSupport ⇑χ) (F G : Ambient μ) (q : Point 2) (R : ℝ) (i j : Fin 3) :
    moment hμ hs d J s χ F G (fun x => (R⁻¹ • (x-q)) i) j =
      R⁻¹ * (moment hμ hs d J s χ F G (fun x => x i) j -
        q i * moment hμ hs d J s χ F G (fun _ => 1) j) := by
  unfold moment
  rw [Finset.mul_sum _ _ (q i), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hi := moment_integrable hμ hs hJ s hc (continuous_apply i) k j F G
  have ht := (moment_integrable hμ hs hJ s hc (continuous_const (y := (1 : ℝ))) k j F G).const_mul
    (q i)
  rw [← integral_const_mul (q i), ← integral_sub hi ht, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem moment_rescale_coord (hJ : ∀ i j, Mode hs d (J i j))
    (hc : HasCompactSupport ⇑χ) (hR : 0 < R) (hr : 0 < r) (hs' : 0 < s)
    (q : Point 2) (G : Ambient μ) (i j : Fin 3) :
    moment hμ hs d J s χ (insertAt hμ hs Δ u 0 r) (unplace hμ hs q R G) (fun x => x i) j =
      R^(d+Δ-3) * (moment hμ hs d J (R*s) (rescale χ q R hc hR)
        (insertAt hμ hs Δ u q (R*r)) G (fun x => x i) j -
        q i * moment hμ hs d J (R*s) (rescale χ q R hc hR)
          (insertAt hμ hs Δ u q (R*r)) G (fun _ => 1) j) := by
  have hp := Real.rpow_sub hR (d+Δ-2) 1
  rw [Real.rpow_one, show d+Δ-2-1 = d+Δ-3 by ring, div_eq_mul_inv] at hp
  rw [moment_rescale hμ hs hJ hc hR hr hs', moment_affine hμ hs hJ _ (rescale_compact q hc hR),
    ← mul_assoc, ← hp]

theorem rotation_rescale (hJ : ∀ i j, Mode hs d (J i j))
    (hc : HasCompactSupport ⇑χ) (hR : 0 < R) (hr : 0 < r) (hs' : 0 < s)
    (q : Point 2) (G : Ambient μ) (i j : Fin 3) :
    rotation hμ hs d J s χ (insertAt hμ hs Δ u 0 r) (unplace hμ hs q R G) i j =
      R^(d+Δ-3) * (rotation hμ hs d J (R*s) (rescale χ q R hc hR)
        (insertAt hμ hs Δ u q (R*r)) G i j -
        (q i * moment hμ hs d J (R*s) (rescale χ q R hc hR)
          (insertAt hμ hs Δ u q (R*r)) G (fun _ => 1) j -
         q j * moment hμ hs d J (R*s) (rescale χ q R hc hR)
          (insertAt hμ hs Δ u q (R*r)) G (fun _ => 1) i)) := by
  unfold rotation
  rw [moment_rescale_coord hμ hs hJ hc hR hr hs', moment_rescale_coord hμ hs hJ hc hR hr hs',
    ← mul_sub, sub_sub_sub_comm]

theorem rotation_rescale_zero (hJ : ∀ i j, Mode hs d (J i j))
    (hc : HasCompactSupport ⇑χ) (hR : 0 < R) (hr : 0 < r) (hs' : 0 < s)
    (G : Ambient μ) (i j : Fin 3) :
    rotation hμ hs d J s χ (insertAt hμ hs Δ u 0 r) (unplace hμ hs 0 R G) i j =
      R^(d+Δ-3) * rotation hμ hs d J (R*s) (rescale χ 0 R hc hR)
        (insertAt hμ hs Δ u 0 (R*r)) G i j := by
  simpa only [Pi.zero_apply, zero_mul, sub_zero] using
    rotation_rescale hμ hs (u := u) hJ hc hR hr hs' 0 G i j

end StressTensor.IsingIII.RadialSpin.Odd
