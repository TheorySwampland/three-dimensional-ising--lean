module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic.Linarith

/-! Incommensurable logarithms let two geometric sequences sample every
positive ratio. Both indices can be taken arbitrarily far out. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set
open scoped Topology

variable {x y : ℝ}

/-- Dense integer combinations written with a minus sign on the second generator. -/
private theorem int_combination_between (h : Irrational (x / y)) {u v : ℝ} (huv : u < v) :
    ∃ i j : ℤ, u < i * x - j * y ∧ i * x - j * y < v := by
  have hd : Dense (↑(AddSubgroup.zmultiples x ⊔ AddSubgroup.zmultiples y) : Set ℝ) := by
    rw [AddSubgroup.zmultiples_eq_closure, AddSubgroup.zmultiples_eq_closure,
      ← AddSubgroup.closure_union, singleton_union]
    exact dense_addSubgroupClosure_pair_iff.mpr h
  obtain ⟨z, hz, he⟩ := hd.exists_between huv
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hz
  obtain ⟨i, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  refine ⟨i, -j, ?_⟩
  simpa only [Int.cast_neg, neg_mul, sub_neg_eq_add, zsmul_eq_mul, mem_Ioo] using he

/-- A sufficiently small nonzero difference of integer multiples of two
positive numbers forces the two coefficients to have the same strict sign. -/
private theorem small_positive_indices (hx : 0 < x) (hy : 0 < y)
    (h : Irrational (x / y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ i j : ℤ, 1 ≤ i ∧ 1 ≤ j ∧ |i * x - j * y| < ε := by
  obtain ⟨i, j, hp, hlt⟩ := int_combination_between h (lt_min hε (lt_min hx hy))
  obtain ⟨he, hxy⟩ := lt_min_iff.mp hlt
  obtain ⟨hx', hy'⟩ := lt_min_iff.mp hxy
  by_cases hi : 1 ≤ i
  · have hj : 1 ≤ j := by
      by_contra! hj
      have hix := le_mul_of_one_le_left hx.le (show (1 : ℝ) ≤ i by exact_mod_cast hi)
      have hjy := mul_nonpos_of_nonpos_of_nonneg (show (j : ℝ) ≤ 0 by exact_mod_cast
        (show j ≤ 0 by omega)) hy.le
      linarith
    exact ⟨i, j, hi, hj, by rwa [abs_of_pos hp]⟩
  · have hj : j ≤ -1 := by
      by_contra! hj
      have hix := mul_nonpos_of_nonpos_of_nonneg (show (i : ℝ) ≤ 0 by exact_mod_cast
        (show i ≤ 0 by omega)) hx.le
      have hjy := mul_nonneg (show (0 : ℝ) ≤ j by exact_mod_cast (show 0 ≤ j by omega)) hy.le
      linarith
    have hi' : 1 ≤ -i := by
      have hjy := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ -1 by exact_mod_cast hj) hy.le
      have hix : (i : ℝ) * x < 0 := by linarith
      have hit : (i : ℝ) < 0 := neg_of_mul_neg_left hix hx.le
      have : i < 0 := by exact_mod_cast hit
      omega
    refine ⟨-i, -j, hi', by omega, ?_⟩
    rw [Int.cast_neg, Int.cast_neg, neg_mul, neg_mul, neg_sub_neg, abs_sub_comm,
      abs_of_pos hp]
    exact he

/-- Approximate a prescribed additive shift using two natural indices
beyond a prescribed cutoff. -/
theorem incommensurable_approx (hx : 0 < x) (hy : 0 < y) (h : Irrational (x / y))
    (t : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n m : ℕ, k ≤ n ∧ k ≤ m ∧ |n * x - m * y - t| < ε := by
  obtain ⟨a, b, ha, hb⟩ := int_combination_between h
    (show t - ε / 2 < t + ε / 2 by linarith)
  let N : ℤ := max 1 (max ((k : ℤ) - a) ((k : ℤ) - b))
  have hN : 0 < N := by unfold N; omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨i, j, hi, hj, hsmall⟩ := small_positive_indices hx hy h
    (div_pos (half_pos hε) hN')
  have hn : (k : ℤ) ≤ a + N * i := by
    have h' := le_mul_of_one_le_right hN.le hi
    unfold N at *
    omega
  have hm : (k : ℤ) ≤ b + N * j := by
    have h' := le_mul_of_one_le_right hN.le hj
    unfold N at *
    omega
  refine ⟨(a + N * i).toNat, (b + N * j).toNat, by omega, by omega, ?_⟩
  have hn' : (((a + N * i).toNat : ℕ) : ℝ) = ((a + N * i : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have hm' : (((b + N * j).toNat : ℕ) : ℝ) = ((b + N * j : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [hn', hm', Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul]
  have hmagnitude : |(N : ℝ) * (i * x - j * y)| < ε / 2 := by
    rw [abs_mul, abs_of_pos hN', mul_comm]
    exact (lt_div_iff₀ hN').mp hsmall
  rw [abs_lt] at hmagnitude ⊢
  constructor <;> linarith

/-- For two bases with incommensurable logarithms, every positive ratio is a
limit of ratios of positive powers whose exponents both tend to infinity. -/
theorem geometric_ratio_tendsto {b d s : ℝ} (hb : 1 < b) (hd : 1 < d)
    (hirr : Irrational (Real.log b / Real.log d)) (hs : 0 < s) :
    ∃ n m : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto m atTop atTop ∧
      Tendsto (fun j => b ^ n j / d ^ m j) atTop (𝓝 s) := by
  obtain ⟨ε, _, he, hzero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose n m hn hm hnm using fun j : ℕ =>
    incommensurable_approx (Real.log_pos hb) (Real.log_pos hd) hirr (Real.log s) j (he j)
  refine ⟨n, m, tendsto_atTop_mono hn tendsto_id, tendsto_atTop_mono hm tendsto_id, ?_⟩
  have ht : Tendsto (fun j => (n j : ℝ) * Real.log b - m j * Real.log d)
      atTop (𝓝 (Real.log s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ => dist_nonneg) (fun j => by rw [Real.dist_eq]; exact (hnm j).le)
  simpa only [Function.comp_def, Real.exp_sub, Real.exp_natCast_mul,
    Real.exp_log (zero_lt_one.trans hb), Real.exp_log (zero_lt_one.trans hd),
    Real.exp_log hs] using (Real.continuous_exp.tendsto _).comp ht

/-- Distinct positive powers certify the irrationality needed above. -/
theorem irrational_log_ratio {b d : ℝ} (hb : 1 < b) (hd : 1 < d)
    (h : ∀ n m : ℕ, 0 < n → 0 < m → b ^ n ≠ d ^ m) :
    Irrational (Real.log b / Real.log d) := by
  rintro ⟨q, hq⟩
  have hb' := Real.log_pos hb
  have hd' := Real.log_pos hd
  rw [Rat.cast_def] at hq
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hnum : (0 : ℝ) < q.num := by
    have hh := (div_pos_iff_of_pos_right hden).mp (hq.symm ▸ div_pos hb' hd')
    exact hh
  have hqpos : 0 < q.num := by exact_mod_cast hnum
  have he : (q.num.toNat : ℝ) = q.num := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hqpos.le]
  apply h q.den q.num.toNat q.den_pos (by omega)
  apply Real.log_injOn_pos (pow_pos (zero_lt_one.trans hb) _)
    (pow_pos (zero_lt_one.trans hd) _)
  rw [Real.log_pow, Real.log_pow, he]
  linarith only [(div_eq_div_iff hden.ne' hd'.ne').mp hq]

/-- In particular, the dyadic and triadic meshes are incommensurable. -/
theorem irrational_log_two_div_log_three : Irrational (Real.log 2 / Real.log 3) := by
  apply irrational_log_ratio (b := 2) (d := 3) (by norm_num) (by norm_num)
  intro n m hn _ he
  have he' : (2 : ℕ) ^ n = 3 ^ m := by exact_mod_cast he
  have hdiv : 2 ∣ (3 : ℕ) ^ m := he' ▸ dvd_pow_self 2 hn.ne'
  exact (by decide : ¬2 ∣ (3 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow hdiv)

end UniqueCFT
end
