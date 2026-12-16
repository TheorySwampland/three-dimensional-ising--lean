module

public import UniqueCFT.Geometry.RepairField

/-! Exact angular partition of a circular pressure correction.
The same φ orientation convention is used at both contact points,
including for a negative signed radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairField

open Real MeasureTheory Set Filter

variable (F : RepairField) {p u v : Plane} {s β : ℝ}

def correction (p u : Plane) (s θ : ℝ) : ℝ :=
  -arm (circleArc p u s θ) (normal θ) * F.deficit s (circleArc p u s θ)

theorem continuous_arc (p u : Plane) (s : ℝ) : Continuous (circleArc p u s) :=
  continuous_iff_continuousAt.mpr fun θ => (circleArc_deriv p u s θ).continuousAt

theorem continuous_arm (p u : Plane) (s : ℝ) :
    Continuous (fun θ => arm (circleArc p u s θ) (normal θ)) := by
  unfold arm dot tangent circleArc arcEnd normal
  fun_prop

theorem integrable_correction (p u : Plane) (s a b : ℝ) :
    IntervalIntegrable (F.correction p u s) volume a b :=
  (F.integrable_deficit (continuous_arc p u s) s a b).continuousOn_mul
    (continuous_arm p u s).neg.continuousOn

theorem outgoing (p : Plane) (hu : normal (angle u) = u) (s : ℝ) (hb : 0 ≤ β) :
    (F.wing p (angle u) s 1 β).moment p (angle u) s 1 =
      ∫ θ in angle u..(angle u + Real.sign s * (β / 2)), F.correction p u s θ := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := β / 2)
    (F.correction p u s) (Real.sign s) (angle u)
  rw [mul_zero, add_zero, smul_eq_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (div_nonneg hb two_pos.le)] at h
  rw [← h]
  simp only [AngularPressure.moment, wing, position, correction, hu, one_mul, neg_mul, mul_neg,
    mul_assoc]

theorem reanchor (p u v : Plane) (s θ : ℝ) :
    circleArc (arcEnd p u v s) v s θ = circleArc p u s θ := by
  ext <;> simp [circleArc, arcEnd] <;> ring

theorem incoming (p u : Plane) (hv : normal (angle v) = v) (s : ℝ) (hb : 0 ≤ β) :
    (F.wing (arcEnd p u v s) (angle v) s (-1) β).moment (arcEnd p u v s) (angle v) s (-1) =
      ∫ θ in (angle v - Real.sign s * (β / 2))..angle v, F.correction p u s θ := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := β / 2)
    (F.correction p u s) (-Real.sign s) (angle v)
  rw [mul_zero, add_zero, neg_mul, ← sub_eq_add_neg, smul_eq_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (div_nonneg hb two_pos.le)] at h
  rw [intervalIntegral.integral_symm, ← h, ← integral_neg]
  simp only [AngularPressure.moment, wing, position, correction, hv, neg_mul, one_mul, neg_neg,
    mul_neg, mul_assoc, reanchor]

theorem fraction_mem (hd : 0 < s * (angle v - angle u)) (hb : 0 ≤ β)
    (hw : β ≤ |angle v - angle u|) : fraction u v s β ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold fraction
  rcases mul_pos_iff.mp hd with ⟨hs, h⟩ | ⟨hs, h⟩
  · rw [sign_of_pos hs, one_mul]
    rw [abs_of_pos h] at hw
    exact ⟨div_nonneg (div_nonneg hb two_pos.le) h.le, (div_le_iff₀ h).mpr (by linarith)⟩
  rw [sign_of_neg hs, neg_mul, one_mul, neg_div, ← div_neg]
  rw [abs_of_neg h] at hw
  exact ⟨div_nonneg (div_nonneg hb two_pos.le) (neg_nonneg.mpr h.le),
    (div_le_iff₀ (neg_pos.mpr h)).mpr (by linarith)⟩

theorem interior (p : Plane) (hd : 0 < s * (angle v - angle u)) (hb : 0 ≤ β)
    (hw : β ≤ |angle v - angle u|) :
    (F.middle p u v s β).moment p u v s =
      ∫ θ in (angle u + Real.sign s * (β / 2))..(angle v - Real.sign s * (β / 2)),
        F.correction p u s θ := by
  let q := fraction u v s β
  let d := angle v - angle u
  have hq : q ∈ Icc (0 : ℝ) (1 / 2) := fraction_mem hd hb hw
  have he : d * q = Real.sign s * (β / 2) :=
    mul_div_cancel₀ _ (right_ne_zero_of_mul hd.ne')
  have hf : angle u + d * (1 - q) = angle v - Real.sign s * (β / 2) := by
    rw [mul_sub, mul_one, he]
    unfold d
    ring
  have hs : Ioc q (1 - q) ⊆ Icc (0 : ℝ) 1 :=
    fun _ h => ⟨hq.1.trans h.1.le, h.2.trans (sub_le_self _ hq.1)⟩
  have hi := intervalIntegral.smul_integral_comp_add_mul (a := q) (b := 1 - q)
    (F.correction p u s) d (angle u)
  rw [hf, he, smul_eq_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith [hq.2])] at hi
  rw [← hi, ArcPressure.moment, middle]
  simp only
  let A := fun t => arm (arcPath p u v s t) (normal (arcAngle u v t))
  let B := fun t => -d * F.deficit s (arcPath p u v s t)
  change (∫ t in Icc (0 : ℝ) 1, A t * (Ioc q (1-q)).indicator B t) = _
  simp_rw [← indicator_mul_right _ A B]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hs]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  have ht : angle u + d * t = arcAngle u v t := by rw [arcAngle, mul_comm t]
  simp only [ht, correction, A, B, arcPath]
  ring

end UniqueCFT.Geometry.RepairField
end
