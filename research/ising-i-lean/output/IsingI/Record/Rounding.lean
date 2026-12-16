module

public import IsingI.Record.Interval

/-! Rounding a long interval to the radii of a tent chain, with terminal
radius comparable to a prescribed multiple of the initial record.
The two elementary power estimates follow NonGaussianQFT.Scale.Low. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

namespace Record

/-- Truncate to a leading digit after dividing by the required inner
radius. Multiplying back preserves the factor-two rounding loss. -/
theorem exists_buffered_rad {d m b n n₀ : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (hb : 0 < b)
    (hn : (d^16)^n₀ * m^4 * b ≤ n) :
    ∃ t N : ℕ, b ≤ t ∧ t < d^16 * b ∧ n₀ ≤ N ∧
      rad d t N 0 * m^4 ≤ n ∧ n < 2 * rad d t N 0 * m^4 := by
  obtain ⟨a, N, ha, ha', hN, h₁, h₂⟩ :=
    exists_leading_rad hd hm ((Nat.le_div_iff_mul_le hb).mpr hn)
  refine ⟨a*b, N, Nat.le_mul_of_pos_left _ ha, Nat.mul_lt_mul_of_pos_right ha' hb, hN, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) ((Nat.le_div_iff_mul_le hb).mp h₁)
    unfold rad
    ring
  · refine ((Nat.div_lt_iff_lt_mul hb).mp h₂).trans_eq ?_
    unfold rad
    ring

/-- The exponent loss is small enough that rounding and the enlargement by
`m^4` together cost at most `4 m^7`. -/
theorem enlargement_bound {m p : ℝ} (hm : 1 ≤ m) (hp : p ≤ 7/4) :
    (2 * m^4) ^ p ≤ 4 * m^7 := by
  have hm₀ : 0 ≤ m := zero_le_one.trans hm
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← Real.rpow_natCast_mul hm₀]
  have ha : (2 : ℝ)^p ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num; linarith : p ≤ (2 : ℕ))).trans_eq (by norm_num)
  have hb : m ^ ((4 : ℕ) * p) ≤ m^7 := by
    rw [← Real.rpow_natCast m 7]
    apply Real.rpow_le_rpow_of_exponent_le hm
    norm_num
    linarith
  exact mul_le_mul ha hb (by positivity) (by norm_num)

/-- The power for passing through `j` steps is bounded by the product of
a fixed rounding cost and `j` copies of the prescribed step cost. -/
theorem inner_bound {a d L ε : ℝ} (ha : 1 ≤ a) (hd : 0 < d)
    (hε : ε < 1/4) (hL : d ^ (16 * ε) ≤ L) (j : ℕ) :
    (a * d^(16*j)) ^ ((3 + 2*ε)/2) ≤ a^2 * (d^24 * L)^j := by
  have ha₀ := zero_le_one.trans ha
  rw [Real.mul_rpow ha₀ (by positivity), ← Real.rpow_natCast_mul hd.le]
  have he : ((16*j : ℕ) : ℝ) * ((3 + 2*ε)/2) = ((24:ℕ) + 16*ε) * (j : ℝ) := by
    push_cast
    ring
  rw [he, Real.rpow_mul_natCast hd.le, Real.rpow_add hd, Real.rpow_natCast]
  apply mul_le_mul _ _ (by positivity) (sq_nonneg _)
  · rw [← Real.rpow_natCast a 2]
    apply Real.rpow_le_rpow_of_exponent_le ha
    norm_num
    linarith
  · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL (by positivity)) _

/-- Cancel the volume part of the susceptibility growth along the chain.
This leaves exactly the allowed loss squared per step. -/
private theorem mass_from_growth {X Y s r d L A : ℝ} {N : ℕ}
    (hX : 0 ≤ X) (hr : 0 < r) (hd : 0 < d) (hs : r * d^(16*N) ≤ s)
    (h : X ≤ A^2 * (d^24 * L)^N * Y) :
    X^2 / s^3 ≤ A^4 * (Y^2 / r^3) * (L^2)^N := by
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (A^2 * (d^24 * L)^N * Y)^2 := pow_le_pow_left₀ hX h 2
    _ = A^4 * (Y^2 / r^3) * (L^2)^N * (r * d^(16*N))^3 := by
      rw [pow_mul' d 16 N, mul_pow (d^24) L N, pow_right_comm d 24 N, pow_right_comm L 2 N]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by positivity)

/-- The correction at the innermost layer pays the susceptibility mass of
the original record, not the absolute size of the terminal radius. -/
theorem terminal_bound (ν : CriticalState) {δ L : ℝ} {r n d t N : ℕ}
    (hr : 0 < r) (hd : 0 < d) (hrt : r ≤ t)
    (hδ : 0 < δ) (hδ' : δ < 1/4) (hstep : (d : ℝ)^(16 * δ) ≤ L)
    (hsn : rad d t N 0 ≤ n)
    (hrec : boxSusceptibility ν n ≤
      ((n : ℝ) / r)^((3 + 2*δ)/2) * boxSusceptibility ν r)
    {A : ℝ} (hA : 1 ≤ A)
    (hsize : (n : ℝ) ≤ A * (d : ℝ)^(16*N) * r) :
    mass ν (rad d t N 0) ≤ A^4 * mass ν r * (L^2)^N := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs : (r : ℝ) * (d : ℝ)^(16*N) ≤ (rad d t N 0 : ℝ) := by
    rw [rad, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrt) (by positivity)
  apply mass_from_growth (ν.boxSusceptibility_pos _).le hr' hd' hs
  refine (susceptibility_mono ν hsn).trans (hrec.trans
    (mul_le_mul_of_nonneg_right ?_ (ν.boxSusceptibility_pos r).le))
  refine (Real.rpow_le_rpow (by positivity) ?_ (by positivity)).trans
    (inner_bound hA hd' hδ' hstep N)
  exact (div_le_iff₀ hr').mpr hsize

end Record

end IsingI
end
