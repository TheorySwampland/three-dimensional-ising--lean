module

public import NonGaussianQFT.Scale.LowRecord

/-! Round a susceptibility minimum to the outer radius of a chain of annuli.
A fixed enlargement controls the large scale needed outside the chain. The
remaining estimates compare the outer susceptibility to every inner scale,
with a constant independent of both the geometric base and the exponent loss.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

private theorem susceptibility_mono (ν : CriticalState) : Monotone (boxSusceptibility ν) := by
  intro s n hsn
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => ν.spinCorrelation_nonneg x)
  exact fun _ hx => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans hsn)

/-- The exponent loss is small enough that rounding and the enlargement by
`m^4` together cost at most `4 m^7`. -/
private theorem enlargement_bound {m p : ℝ} (hm : 1 ≤ m) (hp : p ≤ 7/4) :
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
private theorem inner_bound {a d L ε : ℝ} (ha : 1 ≤ a) (hd : 0 < d)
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

/-- If the squared susceptibility fails to grow faster than volume by any
positive power, arbitrarily long chains start at radii with both a controlled
outer enlargement and controlled susceptibility loss down the entire chain. -/
theorem exists_low_record (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, 2 ≤ d → ∀ L : ℝ, 1 < L → ∀ n₀ : ℕ,
      ∃ t N : ℕ, 0 < t ∧ t < d^16 ∧ n₀ ≤ N ∧
        let s := rad d t N 0
        boxSusceptibility ν (s*m^4) ≤ 4 * (m : ℝ)^7 * boxSusceptibility ν s ∧
        ∀ j : ℕ, j ≤ N → boxSusceptibility ν s ≤
          C * ((d : ℝ)^24 * L)^j * boxSusceptibility ν (rad d t N j) := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have ha : 1 ≤ 2 * (m : ℝ)^4 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hm')
  refine ⟨(2 * (m : ℝ)^4)^2, one_le_pow₀ ha, ?_⟩
  intro d hd L hL n₀
  have hd₀ : 0 < d := by omega
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₀
  obtain ⟨ε, hε, hε', hstep⟩ := exists_low_exponent hd' hL
  let p := (3 + 2*ε)/2
  have hp : 0 ≤ p := by unfold p; positivity
  have hbound : p ≤ 7/4 := by unfold p; linarith
  have hb : 0 < (d^16)^n₀ * m^4 := by positivity
  obtain ⟨n, hn, hrec⟩ := exists_susceptibility_low ν h hε (by linarith) hb
  obtain ⟨t, N, ht, ht', hN, hsn, hns⟩ := exists_leading_rad hd hm hn.le
  let s := rad d t N 0
  have hs : 0 < s := rad_pos hd₀ ht _ _
  have hsn' : s ≤ n := (Nat.le_mul_of_pos_right s (pow_pos hm 4)).trans hsn
  have hns' : (n : ℝ) ≤ 2 * (s : ℝ) * m^4 := by exact_mod_cast hns.le
  have hmon := susceptibility_mono ν
  refine ⟨t, N, ht, ht', hN, ?_, ?_⟩
  · refine (hmon hsn).trans ((hrec s hs hsn').trans
      (mul_le_mul_of_nonneg_right ?_ (ν.boxSusceptibility_pos s).le))
    refine (Real.rpow_le_rpow (by positivity) ?_ hp).trans (enlargement_bound hm' hbound)
    apply (div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr
    linarith only [hns']
  · intro j hj
    let r := rad d t N j
    have hr : 0 < r := rad_pos hd₀ ht _ _
    have hrs : r ≤ s := rad_antitone hd₀ t N (Nat.zero_le j)
    have he : (r : ℝ) * (d : ℝ)^(16*j) = (s : ℝ) := by
      exact_mod_cast (by simpa [r, s] using rad_mul d t (Nat.zero_le j) hj :
        r * d^(16*j) = s)
    refine (hmon hsn').trans ((hrec r hr (hrs.trans hsn')).trans
      (mul_le_mul_of_nonneg_right ?_ (ν.boxSusceptibility_pos r).le))
    refine (Real.rpow_le_rpow (by positivity) ?_ hp).trans (inner_bound ha hd' hε' hstep j)
    apply (div_le_iff₀ (Nat.cast_pos.mpr hr)).mpr
    rw [← he] at hns'
    linarith only [hns']

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
