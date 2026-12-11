module

public import NonGaussianQFT.Sliding.Normal
public import NonzeroQFT.MirrorSignedGeometry

/-! Extracting transverse second differences from the coordinate and diagonal mirrors. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding

/-- Positive coordinate unit vector. -/
def axis (i : Fin 3) : Site := Pi.single i 1

@[simp] theorem axis_same (i : Fin 3) : axis i i = 1 := Pi.single_eq_same i 1

theorem axis_ne {i j : Fin 3} (h : i ≠ j) : axis j i = 0 := Pi.single_eq_of_ne h 1

/-- An axis has mirror depth twice its coordinate. -/
def along (i : Fin 3) : Normal where
  mirror := coordinateMirror i
  step := axis i
  depth := {
    toFun x := 2 * x i
    map_zero' := by simp
    map_add' x y := by simp [mul_add] }
  height_pos x hx := by
    change 0 < 2 * x i at hx
    change 0 < x i
    omega
  reflected x := by
    funext j
    change reflectSite i x j = (x - (2*x i) • axis i) j
    by_cases h : j = i
    · subst j
      simp [reflectSite]
      omega
    · simp [reflectSite, h, axis_ne h]
  depth_step := by change 2 * axis i i = 2; simp
  unit_component := ⟨i, axis_same _⟩

/-- The normal for the plane on which two coordinates agree. -/
def across (i j : Fin 3) (h : i ≠ j) : Normal where
  mirror := diagonalMirror i j h
  step := axis i - axis j
  depth := {
    toFun x := x i - x j
    map_zero' := by simp
    map_add' x y := by simp only [Pi.add_apply]; abel }
  height_pos _ hx := hx
  reflected x := by
    funext k
    change x (Equiv.swap i j k) = (x - (x i - x j) • (axis i - axis j)) k
    by_cases hi : k = i
    · subst k
      simp [axis_ne h]
    by_cases hj : k = j
    · subst k
      simp [axis_ne h.symm]
    · simp [axis_ne hi, axis_ne hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  depth_step := by
    change (axis i - axis j) i - (axis i - axis j) j = 2
    simp [axis_ne h, axis_ne h.symm]
  unit_component := ⟨i, by simp [axis_ne h]⟩

/-- The normal for the plane on which two coordinates sum to zero. -/
def oblique (i j : Fin 3) (h : i ≠ j) : Normal where
  mirror := negativeDiagonalMirror i j h
  step := axis i + axis j
  depth := {
    toFun x := x i + x j
    map_zero' := by simp
    map_add' x y := by simp only [Pi.add_apply]; abel }
  height_pos _ hx := hx
  reflected x := by
    funext k
    change negativeDiagonalSite i j x k = (x - (x i + x j) • (axis i + axis j)) k
    rw [negativeDiagonalSite_apply i j h]
    by_cases hi : k = i
    · subst k
      simp [axis_ne h]
    by_cases hj : k = j
    · subst k
      simp [h.symm, axis_ne h.symm]
    · simp [hi, hj, axis_ne hi, axis_ne hj]
  depth_step := by
    change (axis i + axis j) i + (axis i + axis j) j = 2
    norm_num [axis_ne h, axis_ne h.symm]
  unit_component := ⟨i, by simp [axis_ne h]⟩

/-- Coordinate increment used by site-plane reflection positivity. -/
def hop (i : Fin 3) := (2 : ℤ) • axis i

@[simp] theorem hop_same (i : Fin 3) : hop i i = 2 := by
  simp [hop]

theorem hop_ne {i j : Fin 3} (h : i ≠ j) : hop j i = 0 := by
  simp [hop, axis_ne h]

theorem second_along {ν : CriticalState} (m : SelectionMMS ν)
    {k : ℕ} (hk : 0 < k) (i : Fin 3) {x : Site} (hx : 8 * (k : ℤ) ≤ x i) :
    (k : ℝ)^2 * |second (spinCorrelation ν) (hop i) x| ≤ axialCorrelation ν k :=
  (along i).second_le m hk (by change 16 * (k : ℤ) ≤ 2 * x i; omega)

/-- An exact difference identity converts an increment perpendicular to a
long axis into increments in directions with a large normal component. -/
theorem second_identity (G : Site → ℝ) (e w x : Site) :
    2 * second G e x = second G (w + e) x + second G (w - e) x -
      second G w (x + e) - second G w (x - e) := by
  unfold second
  rw [show x - (w + e) = x - e - w by abel, show x + (w + e) = x + e + w by abel,
    show x - (w - e) = x + e - w by abel, show x + (w - e) = x - e + w by abel]
  ring

private theorem four_bounds {a b c d y q r : ℝ} (hr : 0 ≤ r)
    (he : 2 * y = a + b - c - d)
    (ha : r * |a| ≤ q) (hb : r * |b| ≤ q) (hc : r * |c| ≤ q) (hd : r * |d| ≤ q) :
    r * |y| ≤ 2 * q := by
  rw [← abs_of_nonneg hr, ← abs_mul] at ha hb hc hd ⊢
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  have h := congrArg (fun z => r * z) he
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem second_transverse_pos {ν : CriticalState} (m : SelectionMMS ν)
    {k : ℕ} (hk : 0 < k) {i j : Fin 3} (hij : i ≠ j) {x : Site}
    (hx : 16 * (k : ℤ) + |x j| ≤ x i) :
    (k : ℝ)^2 * |second (spinCorrelation ν) (hop j) x| ≤ 2 * axialCorrelation ν k := by
  have h₁ := le_abs_self (x j)
  have h₂ := neg_le_abs (x j)
  have h₀ := abs_nonneg (x j)
  have ha := (oblique i j hij).second_le (z := x) m hk (by
    change 16 * (k : ℤ) ≤ x i + x j
    omega)
  have hb := (across i j hij).second_le (z := x) m hk (by
    change 16 * (k : ℤ) ≤ x i - x j
    omega)
  change _ * |second _ ((2 : ℤ) • (axis i + axis j)) _| ≤ _ at ha
  change _ * |second _ ((2 : ℤ) • (axis i - axis j)) _| ≤ _ at hb
  rw [smul_add] at ha
  rw [smul_sub] at hb
  apply four_bounds (sq_nonneg _) (second_identity _ (hop j) (hop i) x) ha hb
  · exact second_along m hk i (by rw [Pi.add_apply, hop_ne hij]; omega)
  · exact second_along m hk i (by rw [Pi.sub_apply, hop_ne hij]; omega)

theorem second_transverse {ν : CriticalState} (m : SelectionMMS ν)
    {k : ℕ} (hk : 0 < k) {i j : Fin 3} (hij : i ≠ j) {x : Site}
    (hx : 16 * (k : ℤ) + |x j| ≤ |x i|) :
    (k : ℝ)^2 * |second (spinCorrelation ν) (hop j) x| ≤ 2 * axialCorrelation ν k := by
  by_cases h : 0 ≤ x i
  · rw [abs_of_nonneg h] at hx
    exact second_transverse_pos m hk hij hx
  rw [abs_of_neg (lt_of_not_ge h)] at hx
  let y := Function.update x i (-x i)
  have hy : 16 * (k : ℤ) + |y j| ≤ y i := by
    simp only [y, Function.update_of_ne hij.symm, Function.update_self]
    omega
  have hsub : y - hop j = Function.update (x - hop j) i (-(x - hop j) i) := by
    funext t
    by_cases ht : t = i
    · subst t
      simp [y, hop_ne hij]
    · simp [y, ht]
  have hadd : y + hop j = Function.update (x + hop j) i (-(x + hop j) i) := by
    funext t
    by_cases ht : t = i
    · subst t
      simp [y, hop_ne hij]
    · simp [y, ht]
  have hb := second_transverse_pos m hk hij hy
  unfold second at hb ⊢
  rw [hsub, hadd, ν.spinCorrelation_reflect (x - hop j), ν.spinCorrelation_reflect (x + hop j),
    show spinCorrelation ν y = spinCorrelation ν x from ν.spinCorrelation_reflect x i] at hb
  exact hb

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding
end
