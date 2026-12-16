module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitThresholdGap
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! A different test can be chosen at each length threshold. It need
only translate every short connected stretch without changing its
chords. Its jumps elsewhere are paid by the long-chord budget. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {p : ℕ → E} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ} {K : ℝ}

def LocalWork (p : ℕ → E) (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) (K : ℝ) : Prop :=
  let G := gaps (sites Fin.val w)
  ∀ t ≥ (0:ℝ), ∃ H : ℕ → E,
    (∑ i, w i * ⟪J i,H i⟫) ≤ 0 ∧
    (∀ q ∈ G, ‖chord p q‖ ≤ t → chord H q = chord p q) ∧
    ∀ q ∈ G, t < ‖chord p q‖ → ‖chord H q‖ ≤ K*t

theorem LocalWork.threshold (h : LocalWork p J w K) (hn : net J w = 0) :
    Threshold p J w K := by
  intro t ht _
  obtain ⟨H,hh,hs,hl⟩ := h t ht
  let G := gaps (sites Fin.val w)
  let A := fun q : ℕ × ℕ => ⟪flow Fin.val J w q.1,chord H q⟫
  have hu : 0 ≤ ∑ q ∈ G, A q := by
    rw [← neg_nonpos]
    have he := gap_sum hn H
    simp only [real_inner_smul_left] at he
    exact le_trans he.symm.le hh
  rw [← sum_filter_add_sum_filter_not G (fun q => ‖chord p q‖ ≤ t) A] at hu
  simp only [not_le] at hu
  rw [zero_add,neg_le_iff_add_nonneg,mul_sum]
  refine hu.trans (add_le_add (sum_le_sum fun q hq => ?_) (sum_le_sum fun q hq => ?_))
  · obtain ⟨hq,hqt⟩ := mem_filter.mp hq
    exact (congrArg (fun x => ⟪flow Fin.val J w q.1,x⟫) (hs q hq hqt)).le
  obtain ⟨hq,hqt⟩ := mem_filter.mp hq
  rw [mul_comm]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hl q hq hqt) (norm_nonneg _))

theorem localWork_of_centers (h : ∀ t ≥ (0:ℝ), ∃ c : ℕ → E,
    (∑ i, w i * ⟪J i,p i-c i⟫) ≤ 0 ∧
    (∀ q ∈ gaps (sites Fin.val w), ‖chord p q‖ ≤ t → c q.2 = c q.1) ∧
    ∀ i ∈ sites Fin.val w, ‖p i-c i‖ ≤ K*t) : LocalWork p J w (2*K) := by
  intro t ht
  obtain ⟨c,hc,he,hb⟩ := h t ht
  refine ⟨fun i => p i-c i,hc,?_,?_⟩
  · intro q hq hqt
    simp only [chord,he q hq hqt,sub_sub_sub_cancel_right]
  intro q hq _
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hq).1
  exact (norm_sub_le _ _).trans ((add_le_add (hb _ hj) (hb _ hi)).trans_eq
    (by rw [mul_assoc,two_mul]))

end UniqueCFT.Rigidity.Velocity.Circuit
end
