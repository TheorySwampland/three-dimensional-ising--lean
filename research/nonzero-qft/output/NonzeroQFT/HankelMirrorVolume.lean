module

public import NonzeroQFT.HankelPacket
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral

/-! Lebesgue measure and the probe transformations in reflected polynomial kernels. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

/-- The lattice reflection identities make the physical linear map an involution. -/
theorem FieldMirror.reflect_involutive (m : FieldMirror) : Function.Involutive m.reflect := by
  let L := m.reflect.toLinearEquiv.toLinearMap
  let b := Pi.basisFun ℝ (Fin 3)
  have hL : L.comp L = LinearMap.id := by
    apply b.ext
    intro i
    have hb : latticePoint 1 (Pi.single i 1) = b i := by
      ext j
      by_cases h : j = i <;> simp [b, latticePoint, h]
    change m.reflect (m.reflect (b i)) = b i
    rw [← hb, m.reflect_grid, m.reflect_grid, m.invol]
  intro x
  exact DFunLike.congr_fun hL x

/-- The physical reflection preserves Lebesgue measure. -/
theorem FieldMirror.measurePreserving_reflect (m : FieldMirror) : MeasurePreserving m.reflect := by
  let L := m.reflect.toLinearEquiv.toLinearMap
  have hL : L.comp L = LinearMap.id := LinearMap.ext m.reflect_involutive
  have hsq : LinearMap.det L * LinearMap.det L = 1 := by
    simpa only [LinearMap.det_comp, LinearMap.det_id] using congrArg LinearMap.det hL
  have hdet : |LinearMap.det L| = |(1 : ℝ)| :=
    abs_eq_iff_mul_self_eq.mpr (by rwa [mul_one])
  rw [abs_one] at hdet
  have hne : LinearMap.det L ≠ 0 := by
    intro hz
    simp [hz] at hdet
  refine ⟨m.reflect.continuous.measurable, ?_⟩
  change Measure.map L volume = volume
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hne, abs_inv, hdet, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- Reflecting a real probe preserves its Lebesgue integral. -/
theorem FieldMirror.integral_reflectTest (m : FieldMirror) (f : RealTest) :
    (∫ x, m.reflectTest f x) = ∫ x, f x := by
  simp only [FieldMirror.reflectTest_apply]
  exact m.measurePreserving_reflect.integral_comp m.reflect.toHomeomorph.measurableEmbedding f

/-- Translating a real probe preserves its Lebesgue integral. -/
theorem integral_shiftProbe (u : Point 2) (f : RealTest) :
    (∫ x, shiftProbe u f x) = ∫ x, f x := by
  simp only [shiftProbe_apply]
  exact integral_sub_right_eq_self f u

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
