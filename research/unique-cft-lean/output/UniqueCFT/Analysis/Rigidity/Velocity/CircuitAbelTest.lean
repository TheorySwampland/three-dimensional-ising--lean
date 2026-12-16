module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCuts
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitFits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a packet with nonnegative proper prefixes the rate at its
longest chord controls the entire signed work. The angular loss is
paid once per transported length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℕ} {v : ι → E} {w : ι → ℝ} {n : ℕ}
    {p V : ℕ → E} {C ε : ℝ} {k : ℝ → ℝ}

theorem gap_test (hz : ∀ i, z i ≤ n) (h : net v w = 0) (p : ℕ → E) :
    (∑ q ∈ gaps (sites z w), gapWork p z v w q) = -∑ i, w i * ⟪v i,p (z i)⟫ := by
  rw [gap_work hz h]
  simp only [flow,sum_inner]
  rw [sum_comm]
  have he (i : ι) :
      (∑ j ∈ range n, ⟪if z i ≤ j then w i • v i else 0,p (j+1)-p j⟫) =
      w i * ⟪v i,p n⟫ - w i * ⟪v i,p (z i)⟫ := by
    have hu : (range n).filter (z i ≤ ·) = Ico (z i) n := by
      ext j
      simp [and_comm]
    have ht (j : ℕ) : ⟪if z i ≤ j then w i • v i else 0,p (j+1)-p j⟫ =
        if z i ≤ j then ⟪w i • v i,p (j+1)-p j⟫ else 0 := by
      split <;> simp
    simp only [ht,←sum_filter,hu,←inner_sum]
    rw [sum_Ico_eq_sub _ (hz i),sum_range_sub p,sum_range_sub p,sub_sub_sub_cancel_right,
      real_inner_smul_left,inner_sub_right,mul_sub]
  simp only [he,sum_sub_distrib]
  have hh := congrArg (fun u => ⟪u,p n⟫) h
  simp only [net,sum_inner,real_inner_smul_left,inner_zero_left] at hh
  rw [hh,zero_sub]

theorem Prefix.test (hp : Prefix p z v w) (hz : ∀ i, z i ≤ n)
    (h : net v w = 0) (hε : 0 ≤ ε) (hb : ∀ r, k r ∈ Set.Icc (1:ℝ) C)
    (hm : Antitone k)
    (hv : ∀ i j, w i ≠ 0 → w j ≠ 0 →
      ‖V (z j)-V (z i)-k ‖p (z j)-p (z i)‖ • (p (z j)-p (z i))‖ ≤
        ε * ‖p (z j)-p (z i)‖) :
    ∃ c ∈ Set.Icc (1:ℝ) C,
      c * (-∑ i, w i * ⟪v i,p (z i)⟫) + (∑ i, w i * ⟪v i,V (z i)⟫) ≤
        ε * cost (fun i => ‖p (i+1)-p i‖) n z v w := by
  obtain ⟨c,hc,he⟩ := hp.normalize hb hm
  refine ⟨c,hc,?_⟩
  rw [←gap_test hz h p,←sub_neg_eq_add,←gap_test hz h V]
  refine (sub_le_sub he le_rfl).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (cut_interval_cost hz h p) hε))
  rw [←sum_sub_distrib,mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨⟨h₁,h₂⟩,_⟩ := gap_iff.mp hq
  obtain ⟨i,hi,ei⟩ := site_iff.mp h₁
  obtain ⟨j,hj,ej⟩ := site_iff.mp h₂
  have ht := hv i j hi hj
  rw [ei,ej] at ht
  have hh := (abs_real_inner_le_norm (flow z v w q.1) _).trans
    (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  rw [inner_sub_right,real_inner_smul_right] at hh
  unfold gapWork
  linarith only [(abs_le.mp hh).1]

theorem rate_normalize {c B D K A : ℝ} (hc : c ∈ Set.Icc (1:ℝ) C)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hk : 0 ≤ K) (h : c*A+B-C*D ≤ K) :
    C*A+B-C^2*D ≤ C*K := by
  have hp := zero_lt_one.trans_le hc.1
  have hC := hp.le.trans hc.2
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left h hC,mul_nonneg (sub_nonneg.mpr hc.2) hb,
    mul_nonneg (sub_nonneg.mpr hc.1) (mul_nonneg (sq_nonneg C) hd),
    mul_nonneg (sub_nonneg.mpr hc.1) (mul_nonneg hC hk)]

end UniqueCFT.Rigidity.Velocity.Circuit
end
