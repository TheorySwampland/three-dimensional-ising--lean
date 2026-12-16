module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPacket
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitMovePair
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCombine
import Mathlib.Tactic.Linarith

/-! Scalar pairing with the cost of transporting the full vectors.
When the transverse component is at most the scalar component,
each unit of matched scalar mass carries at most two units of norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E Y : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {z : ι → ℕ} {v : ι → E} {d : ℕ → ℝ} {n : ℕ}

theorem pair (hd : ∀ k < n, 0 ≤ d k) (hz : ∀ i, z i ≤ n)
    (P : E →ₗ[ℝ] Y) (L : E →ₗ[ℝ] ℝ)
    (hP : ∀ x, ‖x‖ ≤ ‖P x‖ + |L x|)
    (hv : ∀ i, ‖P (v i)‖ ≤ |L (v i)|) (hn : net v 1 = 0) :
    ∃ (m : ℕ) (u : Fin m → ι → ℝ) (a : Fin m → ℕ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, (∑ j, u j i) = 1) ∧ (∀ j, a j ≤ n) ∧
      (∀ j, size (u j) ≤ 2) ∧ (∀ j, L (net v (u j)) = 0) ∧
      (∑ j, move d n z v (u j) (a j)) ≤ 2 * cost d n z (L ∘ v) 1 := by
  have hf : (∑ i, (L ∘ v) i) = 0 := by
    have he := net_map L v 1
    rw [hn,map_zero] at he
    simpa only [net,Pi.one_apply,one_smul] using he
  obtain ⟨M,hM,hr,hc,hcut⟩ := matching z hf
  obtain ⟨u,hu,hs,hw,hn',hi,hj,hm⟩ := packets hM hr hc
  let a : ι ⊕ ι × ι → ℕ := Sum.elim z (fun p => z p.1)
  have ha (s) : a s ≤ n := by cases s with
    | inl i => exact hz i
    | inr p => exact hz p.1
  have hz' (i j : ι) : ‖u (.inr (i,j)) j • v j‖ ≤ 2 * M i j := by
    rw [norm_smul_of_nonneg (hu _ _)]
    have he : ‖v j‖ ≤ 2 * |L (v j)| := by linarith only [hP (v j),hv j]
    refine (mul_le_mul_of_nonneg_left he (hu _ _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hm i j) (by norm_num)
  have he : (∑ s, move d n z v (u s) (a s)) ≤ 2 * cost d n z (L ∘ v) 1 := by
    rw [Fintype.sum_sum_type]
    have h₀ (i : ι) : move d n z v (u (.inl i)) (a (.inl i)) = 0 :=
      move_single (fun t ht => congrArg z (hi i t ht)) d n v
    simp only [h₀,sum_const_zero,zero_add]
    exact move_pairs (u := fun t => u (.inr t)) hd hcut hj hz'
  let e := (Fintype.equivFin (ι ⊕ ι × ι)).symm
  refine ⟨_,u ∘ e,a ∘ e,fun _ _ => hu _ _,fun i => ?_,fun _ => ha _,fun _ => hw _,
    fun j => ?_,?_⟩
  · exact (e.sum_comp (fun s => u s i)).trans (hs i)
  · exact (net_map L v (u (e j))).symm.trans (hn' _)
  exact (e.sum_comp (fun s => move d n z v (u s) (a s))).trans_le he

end UniqueCFT.Rigidity.Velocity.Circuit
end
