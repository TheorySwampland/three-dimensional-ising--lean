module

public import UniqueCFT.Analysis.Rigidity.Arc.Quotient
public import UniqueCFT.Analysis.Rigidity.Arc.Coefficient
public import Mathlib.Algebra.Order.Antidiag.Finsupp

/-! A homomorphism killing a given power of the maximal ideal
reads a finite sum over total degrees. First truncate each variable
separately, then remove the remaining high-degree monomials. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open MvPowerSeries IsLocalRing
open scoped Classical

variable {σ R : Type} [CommRing R] [Algebra ℝ R]
    (φ : MvPowerSeries σ ℝ →ₐ[ℝ] R) {N : ℕ}
    (h : maximalIdeal (MvPowerSeries σ ℝ)^(N+1) ≤ RingHom.ker φ.toRingHom)

theorem variable_mem (i : σ) : X i ∈ maximalIdeal (MvPowerSeries σ ℝ) :=
  QuotientRing.maximal_series.mpr (constantCoeff_X i)

include h in
private theorem remove_tail (s : Finset σ) (p : MvPowerSeries σ ℝ)
    (hp : ∀ d : σ →₀ ℕ, (∀ i ∈ s, d i ≤ N) → coeff d p = 0) :
    φ p = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    rw [eq_zero_iff_forall_coeff_zero.mpr (fun d => hp d (by simp)),map_zero]
  | @insert i s _ ih =>
    let m := Finsupp.single i (N+1)
    let q : MvPowerSeries σ ℝ := fun d => coeff (d + m) p
    have hz : φ (X i^(N+1)) = 0 := h (Ideal.pow_mem_pow (variable_mem i) _)
    have hq : φ (p - X i^(N+1)*q) = 0 := by
      apply ih
      intro d hd
      rw [map_sub,X_pow_eq,coeff_monomial_mul]
      by_cases hm : m ≤ d
      · rw [ite_eq_left hm,one_mul,sub_eq_zero]
        change coeff d p = coeff (d-m+m) p
        rw [tsub_add_cancel_of_le hm]
      have hi : d i ≤ N := Nat.le_of_not_gt fun ht => hm (Finsupp.single_le_iff.mpr ht)
      rw [ite_eq_right hm,sub_zero]
      apply hp d
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi
      exact hd j hj
    rwa [map_sub,map_mul,hz,zero_mul,sub_zero] at hq

theorem degree_mem (d : σ →₀ ℕ) (s : Finset σ) :
    (∏ i ∈ s, X i ^ d i) ∈ maximalIdeal (MvPowerSeries σ ℝ)^(∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (variable_mem i) _) ih

variable [Fintype σ]

private theorem member_box (d : σ →₀ ℕ) (h : ∀ i, d i ≤ N) : d ∈ Jet.box σ N :=
  Finset.mem_Iic.mpr h

include h in
theorem read_box (p : MvPowerSeries σ ℝ) :
    φ p = ∑ d ∈ Jet.box σ N,
      algebraMap ℝ R (coeff d p) * ∏ i : σ, φ (X i) ^ d i := by
  let q := ∑ d ∈ Jet.box σ N, monomial d (coeff d p)
  have he : φ (p-q) = 0 := by
    apply remove_tail φ h Finset.univ
    intro d hd
    have hm : d ∈ Jet.box σ N := Finset.mem_Iic.mpr fun i => hd i (Finset.mem_univ i)
    rw [map_sub,sub_eq_zero]
    unfold q
    rw [map_sum,Finset.sum_eq_single_of_mem d hm]
    · rw [coeff_monomial_same]
    exact fun b _ hb => coeff_monomial_ne hb.symm _
  rw [map_sub,sub_eq_zero] at he
  rw [he]
  unfold q
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [monomial_eq',Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    c_eq_algebraMap,map_mul,AlgHom.commutes,map_prod]
  simp only [map_pow]

include h in
theorem read_sum [DecidableEq σ] (p : MvPowerSeries σ ℝ) :
    φ p = ∑ n ∈ Finset.range (N+1), ∑ d ∈ Finset.finsuppAntidiag Finset.univ n,
      algebraMap ℝ R (coeff d p) * ∏ i : σ, φ (X i) ^ d i := by
  let T := fun d : σ →₀ ℕ => algebraMap ℝ R (coeff d p) * ∏ i : σ, φ (X i) ^ d i
  let deg := fun d : σ →₀ ℕ => ∑ i, d i
  have hb (n : ℕ) (hn : n ∈ Finset.range (N+1)) :
      (Finset.finsuppAntidiag Finset.univ n : Finset (σ →₀ ℕ)) =
        (Jet.box σ N).filter (fun d => deg d = n) := by
    ext d
    rw [Finset.mem_filter,Finset.mem_finsuppAntidiag]
    refine ⟨fun hd => ⟨?_,hd.1⟩,fun hd => ⟨hd.2,Finset.subset_univ _⟩⟩
    apply member_box
    intro i
    have hs := Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    exact hs.trans (hd.1.trans_le (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  rw [read_box φ h]
  change ∑ d ∈ Jet.box σ N, T d =
    ∑ n ∈ Finset.range (N+1), ∑ d ∈ Finset.finsuppAntidiag Finset.univ n, T d
  rw [Finset.sum_congr rfl (fun n hn => congrArg (fun s : Finset (σ →₀ ℕ) => ∑ d ∈ s, T d)
    (hb n hn))]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : deg d < N+1
  · rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr hd)]
  rw [Finset.sum_ite_eq,ite_eq_right (fun hh => hd (Finset.mem_range.mp hh))]
  have hz : φ (∏ i, X i ^ d i) = 0 :=
    h (Ideal.pow_le_pow_right (Nat.le_of_not_gt hd) (degree_mem d Finset.univ))
  simp only [map_prod,map_pow] at hz
  unfold T
  rw [hz,mul_zero]

end UniqueCFT.Rigidity.Arc
end
