module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellPacket
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLogArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On an obstructed cluster, every bounded-cost sparse resolution
has arbitrarily large positive signed work at logarithmic arc time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Finset Circuit
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {p : ℕ → E} {l b : ℕ → ℝ}
    {n m N : ℕ} {ε δ K B : ℝ} {u : Fin m → Fin (n+1) → ℝ}

theorem Charge.edge_bound (h : Charge F δ (1/8) n p l b) (hd : 0 ≤ δ) :
    (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) < 8 := by
  have ht : 0 ≤ defect F p l b 0 n := defect_nonneg
  linarith only [h.bound,mul_nonneg hd ht]

theorem Charge.negative (h : Charge F δ (1/8) n p l b)
    (he : 0 ≤ ε) (hd : 2*ε ≤ δ) (hk : ε*K ≤ 1/16)
    (hc : Calibrated F N ε (p 0)) (hp : ∀ i ≤ n, ‖p i-p 0‖ ≤ ‖p 0‖/2)
    (hu : ∀ j i, 0 ≤ u j i) (hs : ∀ i, ∑ j, u j i = 1)
    (hm : ∀ j, size (u j) ≤ N)
    (hJ : ∀ j, net (fun i : Fin (n+1) => current F p l b 0 i) (u j) = 0)
    (hcost : (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val
      (fun i : Fin (n+1) => current F p l b 0 i) (u j)) ≤
      K * ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) :
    let J := fun i : Fin (n+1) => current F p l b 0 i
    (∑ j, charge p J (u j) (fun q => Real.log ‖chord p q‖ / Real.log ‖p 0‖)) < -(1/2) := by
  have ha := h.sum_le he hc hp hu hs hm hJ
  have h₀ : 0 ≤ defect F p l b 0 n := defect_nonneg
  have h₁ : 0 ≤ ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (h.edge i) (sq_nonneg _)
  dsimp only
  linarith only [ha,h.bound,mul_le_mul_of_nonneg_left hcost he,
    mul_le_mul_of_nonneg_right hd h₀,mul_le_mul_of_nonneg_right hk h₁]

theorem Charge.escape (h : Charge F δ (1/8) n p l b)
    (he : 0 ≤ ε) (hd : 2*ε ≤ δ) (hK : 0 ≤ K) (hk : ε*K ≤ 1/16)
    (ha : Real.log ‖p 0‖ < 0) (hl : Real.log ‖p 0‖ ≤ -2*(B + 8*K))
    (hc : Calibrated F N ε (p 0)) (hp : ∀ i ≤ n, ‖p i-p 0‖ ≤ ‖p 0‖/2)
    (hu : ∀ j i, 0 ≤ u j i) (hs : ∀ i, ∑ j, u j i = 1)
    (hm : ∀ j, size (u j) ≤ N)
    (hJ : ∀ j, net (fun i : Fin (n+1) => current F p l b 0 i) (u j) = 0)
    (hcost : (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val
      (fun i : Fin (n+1) => current F p l b 0 i) (u j)) ≤
      K * ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) :
    let J := fun i : Fin (n+1) => current F p l b 0 i
    B + 8*K < ∑ j, charge p J (u j) (fun q => Real.log ‖chord p q‖) ∧
    B < ∑ j, charge p J (u j) (fun q => Real.log (duration p q)) := by
  have hh := h.negative he hd hk hc hp hu hs hm hJ hcost
  simp only [charge_div p _ _ (fun q => Real.log ‖chord p q‖) (Real.log ‖p 0‖),
    ← Finset.sum_div] at hh
  have ht := (div_lt_iff_of_neg ha).mp hh
  have hb := hcost.trans (mul_le_mul_of_nonneg_left
    (h.edge_bound (by linarith only [he,hd])).le hK)
  have hs' := sum_le_sum (s := univ) fun j _ => (abs_le.mp (arc_gap_cost (hJ j) p)).2
  rw [sum_sub_distrib] at hs'
  dsimp only
  constructor <;> linarith only [ht,hl,hb,hs']

end UniqueCFT.Rigidity.Velocity.Shell
end
