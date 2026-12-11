module

public import NonGaussianQFT.Sliding.Geometry

/-! Bounds on the normal derivative in a transverse plane. Near the axis we
average the derivative over a length comparable with the height. Far from it
we integrate the transverse second difference starting at the symmetry plane.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding

/-- A site specified by its normal and transverse coordinates. -/
def point (h : ℤ) (z : ℤ × ℤ) : Site := ![h, z.1, z.2]

@[simp] theorem point_zero (h : ℤ) (z : ℤ × ℤ) : point h z 0 = h := rfl
@[simp] theorem point_one (h : ℤ) (z : ℤ × ℤ) : point h z 1 = z.1 := rfl
@[simp] theorem point_two (h : ℤ) (z : ℤ × ℤ) : point h z 2 = z.2 := rfl

theorem point_add_hop (h : ℤ) (z : ℤ × ℤ) :
    point h z + hop 0 = point (h+2) z := by
  funext i
  fin_cases i <;> simp [hop_ne]

theorem point_sub_hop (h : ℤ) (z : ℤ × ℤ) :
    point h z - hop 0 = point (h-2) z := by
  rw [sub_eq_iff_eq_add, point_add_hop, sub_add_cancel]

theorem point_radius (h : ℤ) (z : ℤ × ℤ) : h.natAbs ≤ latticeRadius (point h z) :=
  Finset.le_sup (f := fun j => (point h z j).natAbs) (Finset.mem_univ 0)

/-- The two-point function at even normal separations. -/
def slice (ν : CriticalState) (z : ℤ × ℤ) (n : ℕ) : ℝ :=
  spinCorrelation ν (point (2*n) z)

theorem slice_second (ν : CriticalState) (z : ℤ × ℤ) (n : ℕ) :
    dec (dec (slice ν z)) n =
      second (spinCorrelation ν) (hop 0) (point (2*(n+1 : ℕ)) z) := by
  unfold dec slice second
  rw [point_sub_hop, point_add_hop, show 2 * ((n+1 : ℕ) : ℤ) - 2 = 2*n by omega,
    show 2 * ((n+1 : ℕ) : ℤ) + 2 = 2 * ((n+1+1 : ℕ) : ℤ) by omega]

theorem slice_zero (ν : CriticalState) (z : ℤ × ℤ) :
    -(2 * dec (slice ν z) 0) =
      second (spinCorrelation ν) (hop 0) (point 0 z) := by
  have he : point (-2) z = Function.update (point 2 z) 0 (-(point 2 z 0)) := by
    funext i
    fin_cases i <;> simp
  unfold dec slice second
  rw [point_sub_hop, point_add_hop, zero_sub, zero_add, he, ν.spinCorrelation_reflect]
  norm_num
  ring

/-- The near estimate is uniform in the transverse point. -/
theorem slice_near {ν : CriticalState} (m : SelectionMMS ν)
    {k : ℕ} (hk : 0 < k) (z : ℤ × ℤ) :
    (k : ℝ) * dec (slice ν z) (4*k) ≤ 2 * axialCorrelation ν k := by
  let a (n : ℕ) := slice ν z (4*k+n)
  have ha (n : ℕ) : 0 ≤ a n := ν.spinCorrelation_nonneg _
  have hb : a 0 ≤ axialCorrelation ν k := by
    refine (m.upper _).trans (m.antitone (le_trans ?_ (point_radius _ _)))
    omega
  have h₂ (n : ℕ) : (k : ℝ)^2 * dec (dec a) n ≤ axialCorrelation ν k := by
    change (k : ℝ)^2 * dec (dec (slice ν z)) (4*k+n) ≤ _
    rw [slice_second]
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg (k : ℝ))).trans
      (second_along m hk 0 ?_)
    rw [point_zero]
    omega
  exact forward_drop_bound hk ha hb h₂

private theorem second_far {ν : CriticalState} (m : SelectionMMS ν)
    {j : ℕ} (hj : 0 < j) {M : ℝ} (hm : (j : ℝ) * axialCorrelation ν j ≤ M)
    {z : ℤ × ℤ} {h : ℤ} (hz : 16 * j + h.natAbs ≤ max z.1.natAbs z.2.natAbs) :
    |second (spinCorrelation ν) (hop 0) (point h z)| ≤ 2 * M / (j : ℝ)^3 := by
  have hex : ∃ i : Fin 3, i ≠ 0 ∧ 16 * (j : ℤ) + |point h z 0| ≤ |point h z i| := by
    rw [point_zero]
    rcases le_total z.1.natAbs z.2.natAbs with h₁ | h₁
    · refine ⟨2, by decide, ?_⟩
      rw [point_two, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      omega
    · refine ⟨1, by decide, ?_⟩
      rw [point_one, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      omega
  obtain ⟨i, hi, hx⟩ := hex
  have h₂ := second_transverse m hj hi hx
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  apply (le_div_iff₀ (pow_pos hj' 3)).mpr
  linarith only [mul_le_mul_of_nonneg_left h₂ hj'.le, hm]

/-- Far from the axis the normal drop is linear in the height and decays with
the inverse cube of the transverse radius. -/
theorem slice_far {ν : CriticalState} (m : SelectionMMS ν)
    {k : ℕ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ n : ℕ, k ≤ n → (n : ℝ) * axialCorrelation ν n ≤ M)
    (z : ℤ × ℤ) (s : ℕ) (hs : s = max z.1.natAbs z.2.natAbs) (hsk : 64*k ≤ s) :
    dec (slice ν z) (4*k) ≤ (10 * 64^3 : ℝ) * k * M / (s : ℝ)^3 := by
  let j := s / 32
  have hkj : k ≤ j := by dsimp [j]; omega
  have hj := hk.trans_le hkj
  let B := 2 * M / (j : ℝ)^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have he (h : ℤ) (hh : h.natAbs ≤ 8*k) :
      |second (spinCorrelation ν) (hop 0) (point h z)| ≤ B :=
    second_far m hj (hm j hkj) (by dsimp [j]; omega)
  have h₀ : dec (slice ν z) 0 ≤ B := by
    have hh := (abs_le.mp (he 0 (by simp))).1
    rw [← slice_zero] at hh
    linarith
  have h₂ (n : ℕ) (hn : n < 4*k) : -dec (dec (slice ν z)) n ≤ B := by
    rw [slice_second]
    exact (neg_le_abs _).trans (he _ (by omega))
  refine (propagate_drop h₀ _ h₂).trans ?_
  have hsj : (s : ℝ) ≤ 64 * (j : ℝ) :=
    by exact_mod_cast (show s ≤ 64*j by dsimp [j]; omega)
  have hk' : (↑(4*k : ℕ) : ℝ) + 1 ≤ 5 * (k : ℝ) :=
    by exact_mod_cast (show 4*k + 1 ≤ 5*k by omega)
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  apply (le_div_iff₀ (pow_pos hs' 3)).mpr
  calc
    _ ≤ (5 * (k : ℝ) * B) * (64 * (j : ℝ))^3 := by gcongr
    _ = _ := by
      dsimp [B]
      field_simp
      ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding
end
