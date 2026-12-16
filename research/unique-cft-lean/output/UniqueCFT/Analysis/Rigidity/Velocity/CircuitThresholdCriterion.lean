module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitThresholdGap
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitThreshold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the weak proper-prefix allowance with the packet
transport budget. A bound on the number of occupied sites makes
the error constant independent of the total path length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n N : ℕ}
    {p : ℕ → E} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ} {K : ℝ}

theorem Threshold.affordable (h : Threshold p J w K) (hn : net J w = 0)
    (hs : size w ≤ N) (hK : 0 ≤ K) : Affordable p J w ((K+1)*(N:ℝ)^2) := by
  unfold Affordable
  intro G d A C ε hc hε r hb hr
  let W (q : ℕ × ℕ) := ‖flow Fin.val J w q.1‖
  have hd (i) (_ : i ∈ G) : 0 ≤ d i := norm_nonneg _
  have hw (i) (_ : i ∈ G) : 0 ≤ W i := norm_nonneg _
  have hA (i) (_ : i ∈ G) : |A i| ≤ W i * d i := abs_real_inner_le_norm _ _
  obtain ⟨m,hm,he⟩ := threshold_rates hK hε hc hd hw hA h hb hr
  have hG : (G.card:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast gaps_card_le_sq Fin.val hs
  have hcost : (∑ i ∈ G, W i*d i) ≤ cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
    refine le_trans ?_ (gap_cost hn p)
    exact sum_le_sum fun _ _ => (mul_comm _ _).le
  refine ⟨m,hm,he.trans (add_le_add le_rfl ?_)⟩
  rw [mul_right_comm (K+1) ε]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by positivity)) hε)
    hcost (sum_nonneg fun i hi => mul_nonneg (hw i hi) (hd i hi)) (by positivity)

theorem ThresholdCurrent.criterion [FiniteDimensional ℝ E] (h : ThresholdCurrent E) :
    Criterion E := by
  obtain ⟨N,B,hB,K,hK,h⟩ := h
  refine ⟨N,B,hB,(K+1)*(N:ℝ)^2,by positivity,?_⟩
  intro F p l b a n hl hℓ J
  obtain ⟨m,u,hu,hs,hc,hn,hk,hp⟩ := h F p l b a n hl hℓ
  exact ⟨m,u,hu,hs,hc,hn,hk,fun j => (hp j).affordable (hn j) (hc j) hK⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
