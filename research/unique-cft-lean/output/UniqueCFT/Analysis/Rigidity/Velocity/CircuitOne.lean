module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCriterion
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSampleFull
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluate each packet on its own fixed-size admissible sample.
All rates and velocity norms have one bound chosen before the length
of the original chain is known. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p V : ℕ → E} {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ} {K C ε : ℝ}

theorem Affordable.work (h : Affordable p J w K) (hn : net J w = 0) (hc : 1 ≤ C)
    (hε : 0 ≤ ε)
    (hv : ∀ q ∈ gaps (sites Fin.val w), rate (chord p q) (chord V q) ∈ Icc (1:ℝ) C ∧
      ‖chord V q-rate (chord p q) (chord V q) • chord p q‖ ≤ ε*‖chord p q‖)
    (hr : ∀ a ∈ gaps (sites Fin.val w), ∀ b ∈ gaps (sites Fin.val w),
      comparable ε 1 ‖chord p a‖ ‖chord p b‖ (rate (chord p a) (chord V a))
        (rate (chord p b) (chord V b))) :
    ∃ m ∈ Icc (1:ℝ) C, (∑ i, ⟪w i • J i,V i⟫) ≤
      m * (∑ i, ⟪w i • J i,p i⟫) +
        (K+1)*ε*cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  let k (q : ℕ × ℕ) := rate (chord p q) (chord V q)
  obtain ⟨m,hm,hs⟩ := h C ε hc hε k (fun q hq => (hv q hq).1) hr
  obtain ⟨hu,_⟩ := gap_error hn p V k hε (fun q hq => (hv q hq).2)
  refine ⟨m,hm,?_⟩
  rw [gap_sum hn V,gap_sum hn p]
  simp only [chord] at hs hu
  linarith only [hs,hu]

variable [FiniteDimensional ℝ E] {F : E → ℝ}

theorem packet_price (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (N : ℕ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ),
      (∀ i ≤ n, p i ∈ closedBall 0 r) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ a i) →
      let J := fun i : Fin (n+1) => current F p l b a i
      ∀ w : Fin (n+1) → ℝ, (∀ i, 0 ≤ w i) → size w ≤ N → net J w = 0 →
      Affordable p J w K →
      (∑ i, w i*(a i*‖p i‖^2))/C ≤
        (∑ i, ⟪w i • J i,p i⟫) +
        (K+1)*ε*cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w +
        C*(∑ i, w i*(‖p i‖*‖force F p l b a i‖)) := by
  obtain ⟨C,hC,r,hr,hs⟩ := sample_full hF hz hn N hε
  refine ⟨C,hC,r,hr,?_⟩
  intro p l b a n hp hb ha J w hw hsize hnet hf
  have hh (i : ℕ) (hi : i ∈ sites Fin.val w) : p i ∈ closedBall 0 r := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hp j (Nat.le_of_lt_succ j.isLt)
  obtain ⟨V,hV,hg,hk⟩ := hs p _ ((card_sites_le _ _).trans hsize) hh
  obtain ⟨m,hm,hwork⟩ := hf.work hnet hC hε.le hg hk
  have hlo := packet_vertex (l := l) hw hb ha hC hV
  have hpos := gap_cost_nonneg (J := J) (w := w) p
  have h₁ : 0 ≤ ∑ i, w i*(a i*‖p i‖^2) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (ha _) (sq_nonneg _))
  have h₂ : 0 ≤ ∑ i, w i*(‖p i‖*‖force F p l b a i‖) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hm' := one_pos.trans_le hm.1
  have hC' := one_pos.trans_le hC
  apply (div_le_div_of_nonneg_left h₁ hm' hm.2).trans
  rw [div_le_iff₀ hm']
  have h₃ := le_mul_of_one_le_right
    (show 0 ≤ (K+1)*ε*cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w by positivity) hm.1
  have h₄ := le_mul_of_one_le_right (mul_nonneg hC'.le h₂) hm.1
  unfold J at hwork h₃ ⊢
  linarith only [hlo,hwork,h₃,h₄]

end UniqueCFT.Rigidity.Velocity.Circuit
end
