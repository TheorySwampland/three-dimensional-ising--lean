module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Reflection
import StressTensor.Shear.Fusion.Probe

/-! Orthogonality, cutoff derivatives and change of variables for the
same product of reflections as the rotation of radial states. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable (i j : Fin 3) (t : ℝ)

theorem planeTurn_continuous : Continuous (planeTurn i j t) :=
  (mirror (planeNormal i j t)).motion.continuous.comp (mirror (axis j)).motion.continuous

theorem planeTurn_integral (f : Point 2 → ℝ) :
    (∫ x, f (planeTurn i j t x)) = ∫ x, f x := by
  have h (w : Point 2) (g : Point 2 → ℝ) : (∫ x, g ((mirror w).motion x)) = ∫ x, g x :=
    (Shear.Fusion.rigid_volume (mirror w)).integral_comp
      (mirror w).motion.toMeasurableEquiv.measurableEmbedding g
  exact (h (axis j) (fun x => f ((mirror (planeNormal i j t)).motion x))).trans
    (h (planeNormal i j t) f)

theorem planeTurn_coordinate (x : Point 2) (a : Fin 3) :
    (∑ b, planeTurn i j t (axis a) b * planeTurn i j t x b) = x a := by
  change planeTurn i j t (axis a) ⬝ᵥ planeTurn i j t x = _
  rw [planeTurn, planeTurn, mirror_dot, mirror_dot, axis_dot]

theorem planeTurn_partial {χ : RealTest} (hχ : Cutoff χ) (x : Point 2) (b : Fin 3) :
    partialTest b χ (planeTurn i j t x) =
      ∑ a, planeTurn i j t (axis a) b * partialTest a χ x := by
  let v := (mirror (axis j)).motion ((mirror (planeNormal i j t)).motion (axis b))
  have hv : planeTurn i j t v = axis b := by
    simp only [planeTurn, v, mirror_twice]
  have hc (a : Fin 3) : v a = planeTurn i j t (axis a) b := by
    have h := planeTurn_coordinate i j t v a
    rw [hv] at h
    change planeTurn i j t (axis a) ⬝ᵥ axis b = v a at h
    exact h.symm.trans (dot_axis _ _)
  have he : v = ∑ a, planeTurn i j t (axis a) b • axis a := by
    funext k
    simp [Finset.sum_apply, axis, Pi.single_apply, hc]
  rw [Ward.partial_apply, planeTurn, hχ.derivative_mirror, hχ.derivative_mirror]
  change fderiv ℝ χ x v = _
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul, Ward.partial_apply, axis]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
