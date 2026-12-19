module

public import StressTensor.IsingIII.RadialSpin.Odd.Field
public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Rescale
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Action
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp

/-! Moving a single insertion and the current around it to another
sphere. The derivative of the cutoff contributes one power of the
radius, while the ambient volume contributes three inverse powers. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d R r s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {u : Space μ} {J : Field μ} {χ : RealTest}

private theorem integral_rescale (hR : 0 < R) (q : Point 2) (f g : Point 2 → ℝ)
    (he : ∀ x, f x = (R^d * R^Δ * R) * g (q + R • x)) :
    (∫ x, f x) = R^(d+Δ-2) * (∫ x, g x) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have ht := Measure.integral_comp_smul_of_nonneg volume
    (fun x : Point 2 => g (q + x)) R (hR := hR.le)
  rw [hdim, smul_eq_mul, integral_add_left_eq_self g] at ht
  simp_rw [he, integral_const_mul]
  rw [ht, Real.rpow_sub hR, Real.rpow_add hR, Real.rpow_two]
  field_simp

/-- Transport the weighted current moment. Only the current needs
a mode bound, as the central sphere vector is moved by the exact action. -/
theorem moment_rescale (hJ : ∀ i j, Mode hs d (J i j))
    (hc : HasCompactSupport ⇑χ) (hR : 0 < R) (hr : 0 < r) (hs' : 0 < s)
    (q : Point 2) (G : Ambient μ) (w : Point 2 → ℝ) (j : Fin 3) :
    moment hμ hs d J s χ (insertAt hμ hs Δ u 0 r) (unplace hμ hs q R G) w j =
      R^(d+Δ-2) * moment hμ hs d J (R*s) (rescale χ q R hc hR)
        (insertAt hμ hs Δ u q (R*r)) G (fun x => w (R⁻¹ • (x-q))) j := by
  rw [moment, moment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => integral_rescale hR q _ _ fun x => ?_
  rw [← bind_insert_place hμ hs (hJ i j) q x hR hs', place_unplace,
    insert_place hμ hs Δ u q 0 hR hr, smul_zero, add_zero,
    bind_smul_middle (insert_bounded hμ hs (hJ i j) _ _), rescale_partial,
    add_sub_cancel_left, inv_smul_smul₀ hR.ne']
  field_simp

theorem moment_rescale_one (hJ : ∀ i j, Mode hs d (J i j))
    (hc : HasCompactSupport ⇑χ) (hR : 0 < R) (hr : 0 < r) (hs' : 0 < s)
    (q : Point 2) (G : Ambient μ) (j : Fin 3) :
    moment hμ hs d J s χ (insertAt hμ hs Δ u 0 r) (unplace hμ hs q R G) (fun _ => 1) j =
      R^(d+Δ-2) * moment hμ hs d J (R*s) (rescale χ q R hc hR)
        (insertAt hμ hs Δ u q (R*r)) G (fun _ => 1) j :=
  moment_rescale hμ hs hJ hc hR hr hs' q G (fun _ => 1) j

end StressTensor.IsingIII.RadialSpin.Odd
