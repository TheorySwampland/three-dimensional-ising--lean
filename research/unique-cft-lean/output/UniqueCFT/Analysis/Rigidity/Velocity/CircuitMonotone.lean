module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitScalar
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitThresholdGap
public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedWork
import Mathlib.Algebra.BigOperators.Fin

/-! Projected monotonicity on the original path follows directly
from nonnegative edge tensions. The criterion for sparse packets
allows a separate orthonormal frame for each packet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {n : ℕ} {p J : ℕ → E} {l : ℕ → ℝ}

theorem monotoneWork_of_tension (B : OrthonormalBasis ι ℝ E)
    (h : ∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k)) (hn : l n = 0)
    (hl : ∀ i, 0 ≤ l i) :
    MonotoneWork B p (fun i : Fin (n+1) => J i) 1 := by
  intro r φ hφ
  have hz : (∑ i ∈ range (n+1), J i) = 0 := by rw [h,hn,zero_smul]
  let V (i : ℕ) := φ ⟪B r,p i⟫ • B r
  have hv (i : ℕ) : ⟪J i,V i⟫ = ⟪J i,B r⟫ * φ ⟪B r,p i⟫ := by
    dsimp only [V]
    rw [real_inner_smul_right,mul_comm]
  simp only [Pi.one_apply,one_mul,← hv]
  rw [Fin.sum_univ_eq_sum_range (fun i => ⟪J i,V i⟫),current_work hz V,neg_nonpos]
  refine sum_nonneg fun i _ => ?_
  dsimp only [V]
  rw [h,real_inner_smul_left,← sub_smul,real_inner_smul_right,
    real_inner_comm (B r) (p (i+1)-p i),inner_sub_right]
  refine mul_nonneg (hl i) ?_
  rcases le_total ⟪B r,p i⟫ ⟪B r,p (i+1)⟫ with h'|h'
  · exact mul_nonneg (sub_nonneg.mpr (hφ h')) (sub_nonneg.mpr h')
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hφ h')) (sub_nonpos.mpr h')

variable [FiniteDimensional ℝ E]

theorem monotoneWork_current (B : OrthonormalBasis ι ℝ E) (F : E → ℝ)
    (p : ℕ → E) (b a : ℕ → ℝ) (hn : l n = 0) (hl : ∀ i, 0 ≤ l i) :
    MonotoneWork B p (fun i : Fin (n+1) => current F p l b a i) 1 :=
  monotoneWork_of_tension B (current_sum F p l b a) hn hl

def MonotoneWorkCurrent (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∃ N : ℕ, ∃ B ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ)
    (n : ℕ), l n = 0 → (∀ i, 0 ≤ l i) →
    let J := fun i : Fin (n+1) => Velocity.current F p l b a i
    ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
      (∀ j, net J (u j) = 0) ∧
      (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤
        B * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 ∧
      ∀ j, ∃ X : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, MonotoneWork X p J (u j)

end UniqueCFT.Rigidity.Velocity.Circuit
end
