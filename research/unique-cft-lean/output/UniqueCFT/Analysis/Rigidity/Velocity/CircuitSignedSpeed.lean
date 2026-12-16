module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitChargeCurrent
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSignedPrice

/-! Only unfavourable changes of speed need an allowance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ}

def SignedCurrent (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∃ N : ℕ, ∃ B ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ),
    l n = 0 → (∀ i, 0 ≤ l i) →
    let J := fun i : Fin (n+1) => current F p l b a i
    ∃ (m : ℕ) (u α : Fin m → Fin (n+1) → ℝ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
      (∀ j, net J (u j) = 0) ∧ (∀ j i, 0 ≤ α j i) ∧
      (∀ j, (∑ i, u j i * ⟪J i,p i⟫) = -(∑ i, u j i * α j i)) ∧
      (∑ j, (3 * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j) + signedPrice p J (u j) (α j))) ≤ B * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2

theorem SignedCurrent.charge (h : SignedCurrent E) : ChargeCurrent E := by
  obtain ⟨N,B,hB,hh⟩ := h
  refine ⟨N,B,hB,?_⟩
  intro F p l b a n hl hℓ J
  obtain ⟨m,u,α,hu,hfull,hsize,hnet,hα,hm,hcost⟩ := hh F p l b a n hl hℓ
  refine ⟨m,u,fun j => 3 * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j) +
    signedPrice p J (u j) (α j),hu,hfull,hsize,?_,hcost⟩
  intro j ε C f V he hf hv
  exact signed_work (hu j) (hα j) (hnet j) (hm j) he hf hv

theorem SignedCurrent.speed (h : SignedCurrent E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), Chain.Speed (closedBall 0 r) F C :=
  h.charge.speed hF hz hn

end UniqueCFT.Rigidity.Velocity.Circuit
end
