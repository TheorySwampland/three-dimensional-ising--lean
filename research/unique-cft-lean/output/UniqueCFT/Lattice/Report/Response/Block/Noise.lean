module

public import UniqueCFT.Lattice.Report.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mean-square cost of private randomizations on a finite table.
The estimate is pointwise in the hidden spin input and is independent
of the alphabet size and of joint dependencies before conditioning. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (p : I → Law A) (w : I → ℝ) (H : A → ℝ)

theorem coordinate_mean (i : I) : (Law.array p).mean (fun x => H (x i)) = (p i).mean H := by
  let f (j : I) (a : A) := if j = i then H a else 1
  have he (x : I → A) : (∏ j, f j (x j)) = H (x i) := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [f]
    · exact fun j _ hj => ite_eq_right hj
  have hu := Law.array_factor p f
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)] at hu
  · simp only [he] at hu
    simpa [f] using hu
  · intro j _ hj
    simp [f,hj]

def noise (i : I) (x : I → A) := w i * (H (x i) - (p i).mean H)

theorem noise_mean (i : I) : (Law.array p).mean (noise p w H i) = 0 := by
  unfold noise
  rw [Law.mean_const_mul,Law.mean_sub,coordinate_mean,Law.mean_const,sub_self,mul_zero]

omit [Fintype I] [DecidableEq I] in
theorem noise_reads (i : I) : Reads {i} (noise p w H i) := by
  intro x y h
  rw [noise,noise,h i (Finset.mem_singleton_self i)]

theorem noise_pair (i j : I) (h : i ≠ j) :
    (Law.array p).mean (fun x => noise p w H i x * noise p w H j x) = 0 := by
  rw [Law.array_disjoint (noise_reads p w H i) (noise_reads p w H j)
    (Finset.disjoint_singleton.mpr h),noise_mean,zero_mul]

theorem noise_second {B : ℝ} (hw : ∀ i, |w i| ≤ B) (hh : ∀ a, |H a| ≤ 1) :
    (Law.array p).mean (fun x => (∑ i, noise p w H i x)^2) ≤
      (Fintype.card I : ℝ) * (2*B)^2 := by
  have hi (i : I) : (Law.array p).mean (fun x => noise p w H i x * noise p w H i x) ≤
      (2*B)^2 := by
    apply Law.mean_le
    intro x
    rw [← sq, ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    rw [noise,abs_mul,mul_comm]
    exact mul_le_mul ((abs_sub _ _).trans ((add_le_add (hh _) ((p i).abs_mean_bound hh)).trans_eq
      (by norm_num))) (hw i) (abs_nonneg _) zero_le_two
  simp only [sq,Finset.sum_mul_sum, Law.mean_sum]
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simpa only [sq] using hi i
  · exact fun j _ hj => noise_pair p w H i j hj.symm

theorem table_error {B : ℝ} (hw : ∀ i, |w i| ≤ B) (hh : ∀ a, |H a| ≤ 1) (t y : ℝ) :
    (Law.array p).mean (fun x => (t * ∑ i, w i * H (x i) - y)^2) ≤
      t^2 * ((Fintype.card I : ℝ) * (2*B)^2) + (t * ∑ i, w i * (p i).mean H - y)^2 := by
  let c := t * ∑ i, w i * (p i).mean H - y
  have he (x : I → A) : (t * ∑ i, w i * H (x i) - y)^2 =
      t^2 * (∑ i, noise p w H i x)^2 + 2*t*c * (∑ i, noise p w H i x) + c^2 := by
    have hu : ∑ i, noise p w H i x = (∑ i, w i * H (x i)) - ∑ i, w i * (p i).mean H := by
      simp only [noise,mul_sub,Finset.sum_sub_distrib]
    rw [hu]
    unfold c
    ring
  simp_rw [he]
  rw [Law.mean_add,Law.mean_add,Law.mean_const_mul,Law.mean_const_mul,Law.mean_const,
    (Law.array p).mean_sum Finset.univ (noise p w H)]
  simp only [noise_mean,Finset.sum_const_zero,mul_zero,add_zero]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (noise_second p w H hw hh) (sq_nonneg t)) _

end UniqueCFT.Report.Response.Block
end
