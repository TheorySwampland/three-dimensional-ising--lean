module

public import StressTensor.IsingIII.EvenCurrent.Exterior.Compare
public import StressTensor.IsingIII.RadialSpin.Odd.Functional.Basic
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Action
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp

/-! Pulling both ambient readings back to the unit sphere costs no
norm. Volume and the cutoff derivative together contribute two powers
of the radius against the current degree. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {d s B R L : ℝ} {J : Odd.Field μ} {χ : RealTest} {F : Ambient μ}

private theorem flux_integral (hR : 0 < R) (f g : Point 2 → ℝ)
    (he : ∀ x, f x = (R ^ d * R) * g (R • x)) :
    (∫ x, f x) = R ^ (d - 2) * (∫ x, g x) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have ht := Measure.integral_comp_smul_of_nonneg volume g R (hR := hR.le)
  rw [hdim, smul_eq_mul] at ht
  simp_rw [he, integral_const_mul]
  rw [ht, Real.rpow_sub hR, Real.rpow_two]
  field_simp

/-- Scale the sphere and the current radius together, pulling back
arbitrary ambient arguments under the inverse isometry. -/
theorem exterior_scale (hJ : Odd.Conserved hμ hcf.1 d J) (hc : HasCompactSupport ⇑χ)
    (hR : 0 < R) (hs : 0 < s) (F G : Ambient μ) (j : Fin 3) :
    Odd.moment hμ hcf.1 d J s χ (unplace hμ hcf.1 0 R F)
      (unplace hμ hcf.1 0 R G) (fun _ => 1) j =
    R ^ (d - 2) * Odd.moment hμ hcf.1 d J (R * s)
      (Odd.rescale χ 0 R hc hR) F G (fun _ => 1) j := by
  rw [Odd.moment, Odd.moment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => flux_integral hR _ _ fun x => ?_
  rw [← Odd.bind_insert_place hμ hcf.1 (hJ.mode i j) 0 x hR hs, place_unplace,
    place_unplace, zero_add, Odd.rescale_partial, sub_zero, inv_smul_smul₀ hR.ne']
  field_simp

/-- When the insertion radius scales with the cutoff, the product of
the moment norm and the radius to the power d - 2 stays bounded. -/
theorem exterior_bound (hJ : Odd.Conserved hμ hcf.1 d J) (hχ : Odd.Cutoff χ)
    (hs : 0 < s) (F G : Ambient μ) (j : Fin 3) :
    ∃ C : ℝ, ∀ (R : ℝ) (hR : 0 < R),
      R ^ (d - 2) * ‖Odd.moment hμ hcf.1 d J (R * s)
        (Odd.rescale χ 0 R hχ.compact hR) F G (fun _ => 1) j‖ ≤ C := by
  obtain ⟨C, hC⟩ := Odd.moment_bound hμ hcf.1 hJ.mode s hχ.compact
    (continuous_const (y := (1 : ℝ))) j
  refine ⟨C * ‖F‖ * ‖G‖, fun R hR => ?_⟩
  have he := hC (unplace hμ hcf.1 0 R F) (unplace hμ hcf.1 0 R G)
  rw [exterior_scale hμ hcf hJ hχ.compact hR hs, norm_mul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hR _).le, LinearIsometry.norm_map,
    LinearIsometry.norm_map] at he
  exact he

end StressTensor.IsingIII.EvenCurrent
end
