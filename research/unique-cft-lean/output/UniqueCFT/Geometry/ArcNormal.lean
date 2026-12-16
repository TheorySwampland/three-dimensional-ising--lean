module

public import UniqueCFT.Geometry.Arc

/-! An explicit choice of five normals for the four-arc repair.
Extracting the vanishing factor a before the square root makes the
first-order computations at zero ordinary continuity statements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

open Filter Real
open scoped Topology

/-- Initial normal at the top of the original circle. -/
def n₀ (_ : ℝ) : Plane := normal 0

/-- Normal after two arcs. -/
def n₂ (a : ℝ) : Plane := normal (-a)

/-- Normal at the return to the original circle. -/
def n₄ (a : ℝ) : Plane := normal (12 * a)

/-- Midpoint of the chord whose endpoints give the missing two normals. -/
def midpoint (a : ℝ) : Plane := n₄ a + (1 / 2 : ℝ) • (n₂ a - n₀ a)

/-- The removable quotient of the squared half-length of the chord by a². -/
def gap (a : ℝ) : ℝ :=
  (sinc (a / 2) / 2) * (25 * sinc (25 * a / 2) - sinc (a / 2) / 2)

/-- The normalized displacement along the quarter turn of the midpoint. -/
def offsetRatio (a : ℝ) : ℝ := √(gap a / square (midpoint a))

/-- The two ends of the chord are given by the signs s = −1, +1. -/
def wing (s a : ℝ) : Plane :=
  midpoint a + (s * a * offsetRatio a) • tangent (midpoint a)

/-- First intermediate normal, at angle asymptotic to 8a. -/
def n₁ : ℝ → Plane := wing (-1)

/-- Third intermediate normal, at angle asymptotic to 15a. -/
def n₃ : ℝ → Plane := wing 1

theorem slope₀ : NormalSlope n₀ 0 := by unfold n₀; simpa using normal_slope 0
theorem slope₂ : NormalSlope n₂ (-1) := by unfold n₂; simpa using normal_slope (-1)
theorem slope₄ : NormalSlope n₄ 12 := normal_slope 12

theorem midpoint_eq (a : ℝ) :
    midpoint a = normal (12 * a) - sin (a / 2) • tangent (normal (-(a / 2))) := by
  have hs : sin a = 2 * sin (a / 2) * cos (a / 2) := by
    calc
      _ = sin (a / 2 + a / 2) := by rw [add_halves]
      _ = _ := by rw [sin_add]; ring
  have hc : cos a = 1 - 2 * sin (a / 2) ^ 2 := by
    calc
      _ = cos (a / 2 + a / 2) := by rw [add_halves]
      _ = _ := by rw [cos_add]; nlinarith [sin_sq_add_cos_sq (a / 2)]
  ext <;> simp [midpoint, n₀, n₂, n₄, tangent, normal, hs, hc] <;> ring

private theorem square_slide (p q : Plane) (s : ℝ) :
    square (p - s • tangent q) = square p - 2 * s * arm p q + s ^ 2 * square q := by
  simp [square, dot, arm, tangent]
  ring

/-- Exact squared half-length of the chord, with no approximation in the angle. -/
theorem midpoint_defect (a : ℝ) :
    1 - square (midpoint a) = sin (a / 2) * (2 * sin (25 * a / 2) - sin (a / 2)) := by
  rw [midpoint_eq, square_slide, square_normal, square_normal, arm_normal,
    show 12 * a - -(a / 2) = 25 * a / 2 by ring]
  ring

theorem midpoint_defect_factored (a : ℝ) : 1 - square (midpoint a) = a ^ 2 * gap a := by
  rw [midpoint_defect, sin_eq_mul_sinc (a / 2), sin_eq_mul_sinc (25 * a / 2)]
  unfold gap
  ring

@[simp] theorem gap_zero : gap 0 = 49 / 4 := by norm_num [gap]
@[simp] theorem midpoint_zero : midpoint 0 = (0, 1) := by simp [midpoint, n₀, n₂, n₄]
@[simp] theorem midpoint_square_zero : square (midpoint 0) = 1 := by
  simp [square, dot]

theorem continuous_gap : Continuous gap := by unfold gap; fun_prop

theorem continuous_midpoint : Continuous midpoint := by
  unfold midpoint n₄ n₂ n₀ normal
  fun_prop

theorem continuous_square_midpoint : Continuous (fun a => square (midpoint a)) := by
  have hc := continuous_midpoint
  unfold square dot
  fun_prop

theorem tendsto_offsetRatio :
    Tendsto offsetRatio (𝓝[>] 0) (𝓝 (7 / 2)) := by
  have h := (continuous_gap.continuousAt (x := 0)).div
    (continuous_square_midpoint.continuousAt (x := 0)) (by simp [square, dot])
  have hq := (continuous_sqrt.continuousAt.comp h).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have he : √((49 : ℝ) / 4) = 7 / 2 := by
    rw [show (49 : ℝ) / 4 = (7 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  unfold offsetRatio
  simpa only [Function.comp_def, Pi.div_apply, gap_zero, midpoint_square_zero, div_one, he] using hq

theorem eventually_chord :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < square (midpoint a) ∧ 0 < gap a := by
  have hq : 0 < square (midpoint 0) := by rw [midpoint_square_zero]; norm_num
  have hg : 0 < gap 0 := by rw [gap_zero]; norm_num
  exact ((continuous_square_midpoint.continuousAt.eventually (lt_mem_nhds hq)).and
    (continuous_gap.continuousAt.eventually (lt_mem_nhds hg))).filter_mono nhdsWithin_le_nhds

theorem wing_unit {s a : ℝ} (hs : s ^ 2 = 1) (hq : 0 < square (midpoint a))
    (hg : 0 ≤ gap a) : square (wing s a) = 1 := by
  have he : square (wing s a) =
      square (midpoint a) + (s * a * offsetRatio a) ^ 2 * square (midpoint a) := by
    simp [wing, square, dot, tangent]
    ring
  rw [he, mul_pow, mul_pow, hs, one_mul, offsetRatio, sq_sqrt (div_nonneg hg hq.le),
    mul_assoc, div_mul_cancel₀ _ hq.ne', ← midpoint_defect_factored]
  ring

theorem midpoint_horizontal :
    Tendsto (fun a => (midpoint a).1 / a) (𝓝[>] 0) (𝓝 (23 / 2)) := by
  have h := slope₄.horizontal.add ((slope₂.horizontal.sub slope₀.horizontal).const_mul (1 / 2))
  norm_num at h
  apply h.congr
  intro a
  simp only [midpoint, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
  ring

theorem midpoint_vertical :
    Tendsto (fun a => (midpoint a).2) (𝓝[>] 0) (𝓝 1) := by
  simpa using (continuous_midpoint.snd.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

theorem wing_slope {s : ℝ} (hs : s ^ 2 = 1) :
    NormalSlope (wing s) (23 / 2 + s * (7 / 2)) := by
  refine ⟨eventually_chord.mono (fun _ h => wing_unit hs h.1 h.2.le), ?_, ?_⟩
  · have h := midpoint_horizontal.add
      ((tendsto_offsetRatio.const_mul s).mul midpoint_vertical)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    simp only [wing, tangent, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
  · have hzero : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hf : Tendsto (fun a => (midpoint a).1) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_midpoint.fst.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h := midpoint_vertical.add (((hzero.const_mul s).mul tendsto_offsetRatio).mul hf.neg)
    simpa [wing, tangent] using h

theorem slope₁ : NormalSlope n₁ 8 := by
  unfold n₁
  convert wing_slope (s := -1) (by norm_num) using 1
  norm_num

theorem slope₃ : NormalSlope n₃ 15 := by
  unfold n₃
  convert wing_slope (s := 1) (by norm_num) using 1
  norm_num

/-- The affine relation between the five normals is exact at all angles. -/
theorem normal_balance (a : ℝ) :
    n₀ a + n₁ a - n₂ a + n₃ a = (2 : ℝ) • n₄ a := by
  ext <;> simp [n₁, n₃, wing, tangent, midpoint] <;> ring

end UniqueCFT.Geometry.FourArc
end
