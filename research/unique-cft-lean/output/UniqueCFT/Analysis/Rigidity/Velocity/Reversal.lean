module

public import UniqueCFT.Analysis.Rigidity.Velocity.Direction
public import UniqueCFT.Analysis.Rigidity.Velocity.Halfspace
public import UniqueCFT.Analysis.Rigidity.Velocity.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One half-space witnesses a large negative projected derivative
whenever the path has a dual obstruction. Its magnitude controls a
fixed fraction of the full weighted path energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {p : ℕ → E} {l b a : ℕ → ℝ} {n : ℕ} {C : ℝ}

def tension (p : ℕ → E) (l a : ℕ → ℝ) (n : ℕ) :=
  (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) + ∑ i ∈ range (n+1), a i * ‖p i‖^2

def defect (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖

def side (F : E → ℝ) (p : ℕ → E) (b : ℕ → ℝ) (n : ℕ) (e : E) :=
  ∑ i ∈ range (n+1), b i * ⟪e,gradient F (p i)⟫ * max 0 ⟪e,p i⟫

theorem defect_nonneg : 0 ≤ defect F p l b a n :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem side_add (F : E → ℝ) (p : ℕ → E) (b : ℕ → ℝ) (n : ℕ) (e : E) :
    side F p b n e + side F p b n (-e) =
      ∑ i ∈ range (n+1), b i * ⟪gradient F (p i),e⟫ * ⟪p i,e⟫ := by
  rw [side,side,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_neg_left,inner_neg_left,real_inner_comm e (p i),real_inner_comm e (gradient F (p i))]
  rcases le_total 0 ⟪e,p i⟫ with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
    ring
  rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
  ring

theorem reverse_projection (hl : l n = 0)
    (hC : (Module.finrank ℝ E : ℝ) ≤ C)
    (hf : C * defect F p l b a n < tension p l a n/2) :
    ∃ e : E, ‖e‖ = 1 ∧
      tension p l a n / (4 * (Module.finrank ℝ E : ℝ)) < -side F p b n e := by
  have hc := (Nat.cast_nonneg _).trans hC
  have ht : 0 < tension p l a n := by
    linarith only [hf,mul_nonneg hc (defect_nonneg (F := F) (p := p) (l := l) (b := b)
      (a := a) (n := n))]
  obtain ⟨e,he,hd⟩ := exists_direction n p l a ht
  have hu := test_linear F p b a hl he
  rw [← side_add] at hu
  have : Nontrivial E := ⟨e,0,norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)⟩
  have hm : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hh : defect F p l b a n < tension p l a n/(Module.finrank ℝ E : ℝ)/2 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2),lt_div_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right hC
      (defect_nonneg (F := F) (p := p) (l := l) (b := b) (a := a) (n := n)),hf]
  have hh' : tension p l a n/(Module.finrank ℝ E : ℝ) +
      (side F p b n e + side F p b n (-e)) ≤ defect F p l b a n :=
    (add_le_add hd le_rfl).trans hu
  rw [show tension p l a n/(4*(Module.finrank ℝ E : ℝ)) =
    tension p l a n/(Module.finrank ℝ E : ℝ)/4 by rw [div_div,mul_comm _ (4:ℝ)]]
  by_cases h : side F p b n e ≤ side F p b n (-e)
  · exact ⟨e,he,by linarith only [h,hh,hh']⟩
  exact ⟨-e,(norm_neg e).trans he,by linarith only [h,hh,hh']⟩

theorem dual_reversal {S : Set E} (hC : (Module.finrank ℝ E : ℝ) ≤ C)
    (h : ¬Chain.Speed S F C) :
    ∃ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ) (e : E), (∀ i ≤ n, p i ∈ S) ∧
      (∀ i, 0 ≤ l i) ∧ (∀ i, n ≤ i → l i = 0) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ a i) ∧ ‖e‖ = 1 ∧
      C * defect F p l b a n < tension p l a n/2 ∧
      tension p l a n/(4*(Module.finrank ℝ E : ℝ)) < -side F p b n e := by
  obtain ⟨n,p,l,b,a,hp,hl,hl',hb,ha,hf⟩ := dual ((Nat.cast_nonneg _).trans hC) h
  obtain ⟨e,he,hh⟩ := reverse_projection (F := F) (a := a) (b := b) (p := p)
    (hl' n le_rfl) hC hf
  exact ⟨n,p,l,b,a,e,hp,hl,hl',hb,ha,he,hf,hh⟩

end UniqueCFT.Rigidity.Velocity
end
