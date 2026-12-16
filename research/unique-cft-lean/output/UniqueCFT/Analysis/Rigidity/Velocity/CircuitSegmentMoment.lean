module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCentered
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSegment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common packet bound on every interval of an ordered path, in
units of any enclosing radius. The bound includes the scaled residual
on the interval in addition to the cost of the vector packets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n a b : ℕ} {p J : ℕ → E} {l : ℕ → ℝ} {s : ℝ} {o : E}

private theorem centered_cost (w : Fin (n+1) → ℝ) (J : ℕ → E) (l : ℕ → ℝ)
    (hb : b ≤ n) (hs : 0 ≤ s) (hp : ∀ k ∈ Ico a b, s*‖p k-o‖ ≤ 1) :
    let V := fun i : Fin (n+1) => momentLift (fun t => p t-o) J l s i
    let v := fun i : Fin (n+1) => J i
    let d := fun i => ‖p (i+1)-p i‖
    cost d n Fin.val v w +
      (∑ k ∈ Ico a b, d k * (s * |residual p Fin.val v w (fun i => credit p l i.val) k|)) ≤
      3 * cost d n Fin.val V w := by
  intro V v d
  have he : Ico a b = (range n).filter (fun k => k ∈ Ico a b) := by
    ext
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [cost,cost,he,sum_filter,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm 3]
  have hd : 0 ≤ d k := norm_nonneg _
  by_cases hk : k ∈ Ico a b
  · rw [ite_eq_left hk,←mul_add]
    exact mul_le_mul_of_nonneg_left (centered_bound w J l k hs (hp k hk)) hd
  rw [ite_eq_right hk,add_zero]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have hx : WithLp.fstₗ 2 ℝ E ℝ (flow Fin.val V w k) = flow Fin.val v w k := by
    rw [←flow_map]; rfl
  rw [←hx]
  exact (WithLp.norm_fst_le E _).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

theorem segment_moment (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (p : ℕ → E) (l : ℕ → ℝ) (n a b : ℕ) (o : E) (s : ℝ),
      b ≤ n → (∀ i, 0 ≤ l i) → 0 < s → (∀ k ∈ Ico a b, s*‖p k-o‖ ≤ 1) →
      let v := fun i : Fin (n+1) => segment p l a b i
      let α := fun i : Fin (n+1) => credit p (segmentRate l a b) i
      let d := fun i => ‖p (i+1)-p i‖
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net v (u j) = 0) ∧
        (∀ j, (∑ i, u j i * ⟪v i,p i⟫) = -(∑ i, u j i * α i)) ∧
        (∑ j, (cost d n Fin.val v (u j) +
          ∑ k ∈ Ico a b, d k * (s * |residual p Fin.val v (u j) α k|))) ≤
            C*(∑ k ∈ Ico a b, l k * d k^2) := by
  obtain ⟨N,C,hC,h⟩ := moment_split_bounded E
  refine ⟨N,3*C,by positivity,?_⟩
  intro p l n a b o s hb hℓ hs hp v α d
  have he (k : ℕ) (_ : k < n) (hk : segmentRate l a b k ≠ 0) : s*‖p k-o‖ ≤ 1 := by
    apply hp
    exact mem_Ico.mpr (Classical.byContradiction fun hn => hk (ite_eq_right hn))
  obtain ⟨m,u,hu,hw,hsize,hnet,hcost⟩ := h (fun i => p i-o) (segment p l a b)
    (segmentRate l a b) n s (segment_center_sum p o l a b)
    (segmentRate_zero l a hb) hs he
  have hh (j : Fin m) := centered_balanced (p := p) (o := o) (J := segment p l a b)
    (l := segmentRate l a b) hs.ne' (hnet j)
  refine ⟨m,u,hu,hw,hsize,fun j => (hh j).1,fun j => (hh j).2,?_⟩
  simp only [sub_sub_sub_cancel_right] at hcost
  rw [fare_segment p o hℓ a hb] at hcost
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_sum]
  exact sum_le_sum fun j _ => centered_cost (u j) (segment p l a b)
    (segmentRate l a b) hb hs.le hp

end UniqueCFT.Rigidity.Velocity.Circuit
end
