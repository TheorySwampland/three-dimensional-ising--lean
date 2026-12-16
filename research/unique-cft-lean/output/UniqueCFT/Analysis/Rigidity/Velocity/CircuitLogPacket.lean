module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLogCost
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLogSample
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTest
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapError
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common bound on the sum of packet fees is enough. The
individual credits and reference logarithms need not be shared
between packets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {ε C : ℝ} {p V : ℕ → E}
    {J : Fin (n+1) → E} {w α : Fin (n+1) → ℝ} {h u : ℕ → ℝ}

def logBudget (p : ℕ → E) (J : Fin (n+1) → E) (w α : Fin (n+1) → ℝ)
    (h : ℕ → ℝ) : ℝ :=
  2 * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w + logPrice p J w α h

theorem log_budget_work {f : ℝ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hh : Consistent p w h) (hε : 0 ≤ ε) (hf : Blend f C ε)
    (hv : ∀ q ∈ gaps (sites Fin.val w),
      ‖chord V q - Blend.ray f (chord p q)‖ ≤ 2*ε*‖chord p q‖) :
    (∑ i, ⟪w i • J i,V i⟫) ≤ (∑ i, ⟪w i • J i,p i⟫) + ε*logBudget p J w α h := by
  have hh' := logarithmic_work hw ha hJ hm hf hh
  have he := (gap_error hJ p V (fun q => f (Real.log ‖chord p q‖)) (by positivity) hv).1
  rw [gap_sum hJ V,gap_sum hJ p,logBudget]
  simp only [chord] at hh' he
  linarith only [hh',he]

variable [FiniteDimensional ℝ E] {F : E → ℝ}

def LogCurrent (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∃ N : ℕ, ∃ B ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ),
    l n = 0 → (∀ i, 0 ≤ l i) →
    let J := fun i : Fin (n+1) => current F p l b a i
    ∃ (m : ℕ) (u α : Fin m → Fin (n+1) → ℝ) (h : Fin m → ℕ → ℝ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
      (∀ j, net J (u j) = 0) ∧ (∀ j i, 0 ≤ α j i) ∧
      (∀ j, (∑ i, u j i * ⟪J i,p i⟫) = -(∑ i, u j i * α j i)) ∧
      (∀ j, Consistent p (u j) (h j)) ∧
      (∑ j, logBudget p J (u j) (α j) (h j)) ≤ B * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2

theorem log_packet (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (N : ℕ) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ),
      (∀ i ≤ n, p i ∈ closedBall 0 r) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ a i) →
      let J := fun i : Fin (n+1) => current F p l b a i
      ∀ (w α : Fin (n+1) → ℝ) (h : ℕ → ℝ), (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ α i) →
      size w ≤ N → net J w = 0 → (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i) →
      Consistent p w h →
      (∑ i, w i*(a i*‖p i‖^2)) - C*(∑ i, w i*(‖p i‖*‖force F p l b a i‖)) ≤
        (∑ i, ⟪w i • J i,p i⟫) + ε * logBudget p J w α h := by
  obtain ⟨C,hC,r,hr,hs⟩ := log_sample hF hz hn N hε
  refine ⟨C,hC,r,hr,?_⟩
  intro p l b a n hp hb ha J w α h hw hα hsize hnet hm hh
  have hx (i : ℕ) (hi : i ∈ sites Fin.val w) : p i ∈ closedBall 0 r := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hp j (Nat.le_of_lt_succ j.isLt)
  obtain ⟨V,f,hV,hf,he⟩ := hs p _ ((card_sites_le _ _).trans hsize) hx
  exact (packet_vertex (l := l) hw hb ha hC hV).trans
    (log_budget_work hw hα hnet hm hh hε.le hf he)

end UniqueCFT.Rigidity.Velocity.Circuit
end
