module

public import UniqueCFT.Analysis.Rigidity.Newton.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every lower term carries at least one factor of the balancing
radius. The other factors are bounded by the larger of this radius
and the angular coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Data.Scale

open Set Metric Filter Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (E × ℝ) × ℝ → ℝ} {a : E} {m : ℕ} {d : Data f a m} (s : d.Scale)

theorem majorant {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (u : ℝ) (j : ℕ) (hj : j ∈ d.indices) :
    |u|^j*(t^s.p)^d.order j ≤ t^s.q*(max |u| (t^s.q))^m := by
  have hp := ht.1.le
  have hi := d.below j hj
  have he : s.q*(m+1-j) ≤ s.p*d.order j := by
    apply le_of_add_le_add_left (a := s.q*j)
    rw [← Nat.mul_add,Nat.add_sub_of_le (Nat.le_succ_of_le hi.le)]
    exact s.le j hj
  have hn : m+1-j = (m-j)+1 := by omega
  rw [← pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp ht.2 he)
    (pow_nonneg (abs_nonneg _) j)).trans ?_
  rw [pow_mul,hn,pow_succ,← mul_assoc,mul_comm _ (t^s.q)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
  have hh := mul_le_mul
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_left |u| (t^s.q)) j)
    (pow_le_pow_left₀ (pow_nonneg hp _) (le_max_right |u| (t^s.q)) (m-j))
    (pow_nonneg (pow_nonneg hp _) _) (pow_nonneg ((abs_nonneg _).trans (le_max_left _ _)) _)
  rwa [← pow_add,Nat.add_sub_of_le hi.le] at hh

theorem lower_sum {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (u : ℝ) (y : E)
    (hc : ∀ j ∈ d.indices, |d.c j (y,t^s.p)| ≤ |d.c j (a,0)|+1) :
    |∑ j ∈ d.indices, u^j*((t^s.p)^d.order j*d.c j (y,t^s.p))| ≤
      (∑ j ∈ d.indices, (|d.c j (a,0)|+1))*(t^s.q*(max |u| (t^s.q))^m) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [← mul_assoc,abs_mul,abs_mul,abs_pow,abs_of_nonneg (pow_nonneg (pow_nonneg ht.1.le _) _),
    mul_comm _ |d.c j (y,t^s.p)|]
  exact mul_le_mul (hc j hj) (s.majorant ht u j hj)
    (mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (pow_nonneg ht.1.le _) _))
      (add_nonneg (abs_nonneg _) zero_le_one)

theorem outer_data (d : Data f a m) :
    ∃ ρ > (0:ℝ), ∀ z ∈ ball ((a,0),0) ρ,
      f z = (∑ j ∈ d.indices, z.2^j*(z.1.2^d.order j*d.c j z.1)) +
        z.2^(m+1)*tail f (m+1) z ∧
      |coeff f (m+1) (a,0)|/2 ≤ |tail f (m+1) z| ∧
      |tail f (m+1) z| ≤ |coeff f (m+1) (a,0)|+1 ∧
      ∀ j ∈ d.indices, |d.c j z.1| ≤ |d.c j (a,0)|+1 := by
  apply Metric.eventually_nhds_iff_ball.mp
  have hp := abs_pos.mpr d.centered.leading
  have ht := (analytic_tail d.centered.analytic (m+1)).continuousAt.abs
  have hl := ht.eventually (Ioi_mem_nhds (show |coeff f (m+1) (a,0)|/2 <
      |tail f (m+1) ((a,0),0)| from half_lt_self hp))
  have hu := ht.eventually (Iio_mem_nhds (show |tail f (m+1) ((a,0),0)| <
      |coeff f (m+1) (a,0)|+1 from lt_add_one _))
  have he : ∀ᶠ z in 𝓝 (a,(0:ℝ)), ∀ j ∈ d.indices, |d.c j z| ≤ |d.c j (a,0)|+1 :=
    (eventually_all_finset _).mpr fun j hj => ((d.analytic j hj).continuousAt.abs.eventually
      (Iio_mem_nhds (lt_add_one |d.c j (a,0)|))).mono fun _ h => h.le
  filter_upwards [d.expansion,hl,hu,(continuous_fst.tendsto ((a,0),(0:ℝ))).eventually he]
    with z hz h₁ h₂ h₃
  exact ⟨hz,h₁.le,h₂.le,h₃⟩

end UniqueCFT.Rigidity.Newton.Data.Scale
end
