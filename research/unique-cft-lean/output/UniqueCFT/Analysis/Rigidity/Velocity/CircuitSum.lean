module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCurrent
import Mathlib.Tactic.Linarith

/-! Recombining the packets recovers both the vertex sums and
the signed work of the original edge currents. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {n m : ℕ} {u : Fin m → Fin (n+1) → ℝ}

theorem full_sum (hs : ∀ i, ∑ j, u j i = 1) (g : ℕ → ℝ) :
    (∑ j, ∑ i, u j i * g i) = ∑ k ∈ range (n+1), g k := by
  rw [sum_comm,← Fin.sum_univ_eq_sum_range g]
  exact sum_congr rfl fun i _ => by rw [← sum_mul,hs,one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {p : ℕ → E} {l b a : ℕ → ℝ}

theorem full_price (hl : l n = 0) (hs : ∀ i, ∑ j, u j i = 1) :
    let J := fun i : Fin (n+1) => current F p l b a i
    (∑ j, ∑ i, ⟪u j i • J i,p i⟫) = -∑ k ∈ range n, l k * ‖p (k+1)-p k‖^2 := by
  simp only [real_inner_smul_left]
  rw [full_sum hs (fun i => ⟪current F p l b a i,p i⟫)]
  simp only [current,inner_sub_left,sum_sub_distrib]
  have h := test_eq F p b a hl p
  simp only [real_inner_self_eq_norm_sq] at h
  linarith only [h]

end UniqueCFT.Rigidity.Velocity.Circuit
end
