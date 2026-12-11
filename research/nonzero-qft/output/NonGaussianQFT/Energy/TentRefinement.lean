module

public import NonGaussianQFT.Energy.Tent

/-! Exact refinement of lattice tents by linear interpolation in each coordinate. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private theorem hat_nonneg_formula {r : ℕ} (hr : 0 < r) {x : ℤ}
    (hx : 0 ≤ x) (hxr : x ≤ r) : hat r x = 1 - (x : ℝ) / r := by
  rw [hat_eq_of_natAbs_le hr (by omega), Nat.cast_natAbs, abs_of_nonneg hx]

/-- On each interval to the right of the origin the hat is affine, including
the intervals where it vanishes identically. -/
private theorem hat_interpolate_nonneg {r m : ℕ} (hr : 0 < r) (hm : 0 < m) {q t : ℤ}
    (hq : 0 ≤ q) (ht : 0 ≤ t) (ht' : t ≤ r) :
    hat (r * m) (r * q + t) = hat m q * hat r t + hat m (q + 1) * hat r (t - r) := by
  by_cases hqm : q < m
  · have hq' : q + 1 ≤ m := by omega
    have hx : (r : ℤ) * q + t ≤ ↑(r * m) := by
      rw [Nat.cast_mul]
      exact le_trans (by rw [mul_add, mul_one]; exact add_le_add_right ht' _)
        (mul_le_mul_of_nonneg_left hq' (Int.natCast_nonneg r))
    rw [show t - (r : ℤ) = -(r - t) by ring, hat_neg,
      hat_nonneg_formula (Nat.mul_pos hr hm) (by positivity) hx,
      hat_nonneg_formula hm hq hqm.le, hat_nonneg_formula hm (by omega) hq',
      hat_nonneg_formula hr ht ht', hat_nonneg_formula hr (by omega) (by omega)]
    push_cast
    field_simp
    ring
  · have hx : (↑(r * m) : ℤ) ≤ r * q + t := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (not_lt.mp hqm) (Int.natCast_nonneg r)).trans
        (le_add_of_nonneg_right ht)
    rw [hat_eq_zero_of_le_natAbs (r := r * m) (x := r * q + t) (by omega),
      hat_eq_zero_of_le_natAbs (r := m) (x := q) (by omega),
      hat_eq_zero_of_le_natAbs (r := m) (x := q + 1) (by omega)]
    ring

private theorem hat_interpolate {r m : ℕ} (hr : 0 < r) (hm : 0 < m) (q t : ℤ)
    (ht : 0 ≤ t) (ht' : t ≤ r) :
    hat (r * m) (r * q + t) = hat m q * hat r t + hat m (q + 1) * hat r (t - r) := by
  by_cases hq : 0 ≤ q
  · exact hat_interpolate_nonneg hr hm hq ht ht'
  have h := hat_interpolate_nonneg hr hm (q := -(q + 1)) (t := r - t)
    (by omega) (by omega) (by omega)
  rw [show (r : ℤ) * -(q + 1) + (r - t) = -(r * q + t) by ring,
    show -(q + 1) + 1 = -q by ring, show (r : ℤ) - t - r = -t by ring,
    show (r : ℤ) - t = -(t - r) by ring] at h
  simpa only [hat_neg, add_comm] using h

/-- Only the two interpolation nodes bracketing the point can contribute. -/
private theorem hat_vanish_away {r : ℕ} {q t i : ℤ} (ht : 0 ≤ t) (ht' : t ≤ r)
    (hi : i ∉ ({q, q + 1} : Finset ℤ)) : hat r (r * q + t - r * i) = 0 := by
  apply hat_eq_zero_of_le_natAbs
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  rcases (show i + 1 ≤ q ∨ q + 2 ≤ i by omega) with hlo | hhi
  · have h := mul_le_mul_of_nonneg_left hlo (Int.natCast_nonneg r)
    rw [mul_add, mul_one] at h
    omega
  · have h := mul_le_mul_of_nonneg_left hhi (Int.natCast_nonneg r)
    rw [mul_add] at h
    omega

/-- Integer refinement of a hat of radius `r * m` by translates of the radius-`r` hat. -/
theorem hat_mul (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (x : ℤ) :
    hat (r * m) x =
      ∑ i ∈ Finset.Icc (-(m : ℤ)) m, hat m i * hat r (x - r * i) := by
  let q := x / (r : ℤ)
  let t := x % (r : ℤ)
  have hx : (r : ℤ) * q + t = x := Int.mul_ediv_add_emod _ _
  have ht : 0 ≤ t := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hr.ne')
  have ht' : t ≤ r := (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hr)).le
  calc
    _ = ∑ i ∈ ({q, q + 1} : Finset ℤ), hat m i * hat r (x - r * i) := by
      rw [Finset.sum_pair (show q ≠ q + 1 by omega), ← hx,
        show (r : ℤ) * q + t - r * q = t by ring,
        show (r : ℤ) * q + t - r * (q + 1) = t - r by ring]
      exact hat_interpolate hr hm q t ht ht'
    _ = _ := by
      apply Finset.sum_congr_of_eq_on_inter _ _ (fun _ _ _ => rfl)
      · intro i _ hi
        rw [Finset.mem_Icc] at hi
        rw [hat_eq_zero_of_le_natAbs (r := m) (x := i) (by omega), zero_mul]
      · intro i _ hi
        rw [← hx, hat_vanish_away ht ht' hi, mul_zero]

/-- Refinement is exact on the lattice. The coefficients are samples of the
larger tent at the coarse nodes, including its zero boundary values. -/
theorem tent_mul (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    tent (r * m) = ∑ i ∈ box m, tent m i • shift (r • i) (tent r) := by
  ext x
  rw [tent_apply, Finsupp.finsetSum_apply]
  simp_rw [hat_mul r m hr hm]
  rw [Finset.prod_univ_sum (κ := fun _ : Fin 3 => ℤ)
    (fun _ => Finset.Icc (-(m : ℤ)) m) (fun j i => hat m i * hat r (x j - r * i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.prod_mul_distrib, Finsupp.smul_apply, smul_eq_mul, shift_apply, tent_apply, tent_apply]
  simp only [Pi.sub_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]

/-- On the coarse grid, sampling the finer profile reproduces the original values. -/
theorem tent_mul_apply_smul (r m : ℕ) (hr : 0 < r) (x : Site) :
    tent (r * m) (r • x) = tent m x := by
  rw [tent_apply, tent_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.smul_apply, nsmul_eq_mul]
  simp only [hat, Nat.mul_eq_zero, hr.ne', false_or, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.cast_mul, mul_div_mul_left _ _ (show (r : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hr.ne')]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
