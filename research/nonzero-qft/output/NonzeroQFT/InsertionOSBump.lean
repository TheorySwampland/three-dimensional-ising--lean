module

public import NonzeroQFT.InsertionOSWord
public import NonzeroQFT.RegularityMoment
import NonzeroQFT.HankelMirrorVolume
import NonzeroQFT.HankelNormal
import NonzeroQFT.RegularityCut

/-! A concrete unit-mass midpoint smearing for the coordinate insertion in (A31). -/

public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom

private def midpointProfile (i : Fin 3) (ε : ℝ) (hε : 0 < ε) : RealTest :=
  let b := unitBumpTest 0 ε hε
  (1 / 2 : ℝ) • (b + (coordinateFieldMirror i).reflectTest b)

private theorem midpointProfile_reflect (i : Fin 3) (ε : ℝ) (hε : 0 < ε) :
    (coordinateFieldMirror i).reflectTest (midpointProfile i ε hε) = midpointProfile i ε hε := by
  apply SchwartzMap.ext
  intro x
  simp only [midpointProfile, FieldMirror.reflectTest_apply, smul_apply,
    add_apply, (coordinateFieldMirror i).reflect_involutive x, add_comm]

private theorem midpointProfile_isUnitBumpAt (i : Fin 3) (ε : ℝ) (hε : 0 < ε) :
    IsUnitBumpAt (midpointProfile i ε hε) 0 ε := by
  let m := coordinateFieldMirror i
  let b := unitBumpTest 0 ε hε
  have hb := isUnitBumpAt_unitBumpTest 0 ε hε
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change 0 ≤ (1 / 2 : ℝ) * (b x + b (m.reflect x))
    exact mul_nonneg (by norm_num) (add_nonneg (hb.nonneg x) (hb.nonneg _))
  · change (∫ x, (1 / 2 : ℝ) * (b x + m.reflectTest b x)) = 1
    rw [integral_const_mul, integral_add b.integrable (m.reflectTest b).integrable,
      m.integral_reflectTest, hb.mass]
    norm_num
  · intro x hx
    by_contra hout
    have h₁ : b x = 0 := by
      by_contra h
      exact hout (hb.support h)
    have h₂ : b (m.reflect x) = 0 := by
      by_contra h
      apply hout
      apply Metric.mem_closedBall.mpr
      calc
        dist x 0 = dist (m.reflect x) (m.reflect 0) :=
          ((coordinateFieldMirror_reflect_isometry i).dist_eq x 0).symm
        _ ≤ ε := by simpa only [map_zero] using Metric.mem_closedBall.mp (hb.support h)
    apply hx
    change (1 / 2 : ℝ) * (b x + b (m.reflect x)) = 0
    simp only [h₁, h₂, add_zero, mul_zero]

/-- A midpoint bump for the coordinate half-space. Averaging its origin profile with the
coordinate reflection makes the translated probe symmetric about the midpoint. -/
def midpointProbe (i : Fin 3) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (hεt : ε < t / 8) :
    Probe (coordinateFieldMirror i) := by
  let c : Point 2 := (t / 2) • Pi.single i 1
  let f := shiftProbe c (midpointProfile i ε hε)
  have hf : IsUnitBumpAt f c ε := by
    simpa only [zero_add] using (midpointProfile_isUnitBumpAt i ε hε).shift c
  refine ⟨f, ?_, ?_⟩
  · exact (isCompact_closedBall c ε).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hf.support Metric.isClosed_closedBall)
  · intro x hx
    by_contra h
    change x i ≤ 0 at hx
    have hd : |x i - t / 2| ≤ ε := calc
      _ = dist (x i) (c i) := by simp [c, Real.dist_eq]
      _ ≤ dist x c := dist_le_pi_dist x c i
      _ ≤ ε := Metric.mem_closedBall.mp (hf.support h)
    have hsmall := hεt.trans (show t / 8 < t / 2 by linarith only [ht])
    linarith [(abs_le.mp hd).1]

/-- The midpoint insertion smearing has nonnegative profile, unit mass and radius `ε`. -/
theorem midpointProbe_isUnitBumpAt (i : Fin 3) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hεt : ε < t / 8) :
    IsUnitBumpAt (midpointProbe i ht hε hεt).val ((t / 2) • (Pi.single i 1 : Point 2)) ε := by
  simpa only [midpointProbe, zero_add] using
    (midpointProfile_isUnitBumpAt i ε hε).shift ((t / 2) • (Pi.single i 1 : Point 2))

/-- Reflection followed by the full forward step fixes the midpoint smearing. -/
theorem midpointProbe_reflect (i : Fin 3) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hεt : ε < t / 8) :
    shiftProbe (t • (Pi.single i 1 : Point 2))
        ((coordinateFieldMirror i).reflectTest (midpointProbe i ht hε hεt).val) =
      (midpointProbe i ht hε hεt).val :=
  midpoint_reflect (coordinate_isForwardNormal i) _ (midpointProfile_reflect i ε hε)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
