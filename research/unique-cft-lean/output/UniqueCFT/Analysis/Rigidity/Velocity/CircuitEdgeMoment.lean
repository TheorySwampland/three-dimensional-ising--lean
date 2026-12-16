module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCalibration
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSummation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Prescribe a finite family of edge tests before splitting. Every
resulting packet sees its flow paired with the tests as if the
original edge currents had been weighted by the next vertex weights.
The estimate on total flow is common to every cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {p J : ℕ → E} {l : ℕ → ℝ} {v : Fin (n+1) → E} {w : Fin (n+1) → ℝ}

def integralTest (R : ℕ → E) (i : ℕ) := ∑ k ∈ range i, R k

omit [InnerProductSpace ℝ E] in
theorem integralTest_sub (R : ℕ → E) (i : ℕ) :
    integralTest R (i+1) - integralTest R i = R i := by
  rw [integralTest,integralTest,sum_range_succ,add_sub_cancel_left]

theorem integralTest_work (hv : net v w = 0) (R : ℕ → E) :
    (∑ i, w i * ⟪v i,integralTest R i⟫) =
      -∑ k : Fin n, ⟪flow Fin.val v w k,R k⟫ := by
  have ht := gap_telescope (z := Fin.val) (n := n) (fun i => Nat.le_of_lt_succ i.isLt)
    hv (fun k u => ⟪u,R k⟫) (fun _ => inner_zero_left _)
  have he (q : ℕ × ℕ) (hq : q ∈ gaps (sites Fin.val w)) :
      ⟪flow Fin.val v w q.1,integralTest R q.2-integralTest R q.1⟫ =
        ∑ k ∈ Ico q.1 q.2, ⟪flow Fin.val v w q.1,R k⟫ := by
    rw [← inner_sum,sum_Ico_eq_sub _ (mem_filter.mp hq).2.1.le]
    rfl
  simp_rw [← real_inner_smul_left]
  rw [gap_sum hv,sum_congr rfl he,ht,← Fin.sum_univ_eq_sum_range]

theorem integralTest_credit (p R : ℕ → E) (l : ℕ → ℝ) (w : Fin (n+1) → ℝ) :
    (∑ i, w i * rateCredit p l (integralTest R) i) =
      ∑ i : Fin n, w i.succ * ⟪l i • (p (i+1)-p i),R i⟫ := by
  rw [Fin.sum_univ_succ]
  simp only [rateCredit,Fin.val_zero,ite_true,mul_zero,zero_add,Fin.val_succ,
    ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,integralTest_sub,real_inner_smul_left]

theorem edge_moments (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (p J : ℕ → E) (l : ℕ → ℝ) (n : ℕ) (R : ι → ℕ → E),
      (∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k)) → l n = 0 →
      let v := fun i : Fin (n+1) => J i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net v (u j) = 0) ∧
        (∀ k < n, (∑ j, ‖flow Fin.val v (u j) k‖) ≤ C*‖flow Fin.val v 1 k‖) ∧
        (∀ j r, (∑ i : Fin n, ⟪flow Fin.val v (u j) i,R r i⟫) =
          ∑ i : Fin n, u j i.succ * ⟪l i • (p (i+1)-p i),R r i⟫) := by
  obtain ⟨N,C,hC,h⟩ := calibrated_uniform E ι
  refine ⟨N,C,hC,?_⟩
  intro p J l n R hj hl v
  obtain ⟨m,u,hu,he,hsize,hnet,hb,ht⟩ := h p J l n (fun r => integralTest (R r)) hj hl
  refine ⟨m,u,hu,he,hsize,hnet,hb,fun j r => ?_⟩
  have hm := ht j r
  rw [integralTest_work (hnet j),integralTest_credit,neg_inj] at hm
  exact hm

theorem edge_prices (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (p J : ℕ → E) (l : ℕ → ℝ) (n : ℕ) (a : ι → ℕ → ℝ),
      (∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k)) → l n = 0 →
      let v := fun i : Fin (n+1) => J i
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
        (∀ j, net v (u j) = 0) ∧
        (∀ k < n, (∑ j, ‖flow Fin.val v (u j) k‖) ≤ C*‖flow Fin.val v 1 k‖) ∧
        (∀ j r, (∑ i : Fin n, a r i * ⟪flow Fin.val v (u j) i,p (i+1)-p i⟫) =
          ∑ i : Fin n, a r i * u j i.succ * (l i * ‖p (i+1)-p i‖^2)) := by
  obtain ⟨N,C,hC,h⟩ := edge_moments E ι
  refine ⟨N,C,hC,?_⟩
  intro p J l n a hj hl v
  obtain ⟨m,u,hu,he,hsize,hnet,hb,ht⟩ := h p J l n
    (fun r i => a r i • (p (i+1)-p i)) hj hl
  refine ⟨m,u,hu,he,hsize,hnet,hb,fun j r => ?_⟩
  have hm := ht j r
  simp only [real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq] at hm
  exact hm.trans (sum_congr rfl fun _ _ => by ring)

end UniqueCFT.Rigidity.Velocity.Circuit
end
