module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitWindowChain
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTest
public import UniqueCFT.Analysis.Rigidity.Velocity.MildUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A local test can depend on the path and the edge coefficients.
The total cost for an arbitrary finite path then contradicts the
normalized dual obstruction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {F : E → ℝ} {C D ε : ℝ}

def WindowLaw (S : Set E) (F : E → ℝ) (C D ε : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℕ → E) (l : ℕ → ℝ), 0 < n → (∀ i ≤ n, p i ∈ S) →
    (∀ i, 0 ≤ l i) → ∃ R > (0:ℝ), ∃ A : ℕ → E, WindowTest F p l n A C R ε D

theorem WindowLaw.test (h : WindowLaw S F C D ε) (he : 0 ≤ ε)
    (n : ℕ) (p : ℕ → E) (l : ℕ → ℝ) (hp : ∀ i ≤ n, p i ∈ S) (hl : ∀ i, 0 ≤ l i) :
    ∃ V : ℕ → E, (∀ i ≤ n, V i ∈ body F C (p i)) ∧
      segmentBill p l n 0 n V ≤ (D+2*ε)*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · obtain ⟨R,hR,A,ht⟩ := h 1 (fun _ => p 0) (fun _ => 0) Nat.one_pos
      (fun _ _ => hp 0 le_rfl) (fun _ => le_rfl)
    obtain ⟨V,hV,_⟩ := ht 0 1 Nat.one_pos le_rfl (fun _ _ => by simp; linarith only [hR])
    exact ⟨V,fun i hi => by
      rw [Nat.eq_zero_of_le_zero hi]
      exact hV 0 (mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩),
      by simp [segmentBill,segment,segmentRate]⟩
  obtain ⟨R,hR,A,ht⟩ := h n p l hn hp hl
  exact ht.global hn hl hR he

variable [FiniteDimensional ℝ E]

theorem WindowLaw.mild (h : WindowLaw S F C D ε) (hc : 1 ≤ C)
    (he : 0 ≤ ε) (hd : D+2*ε ≤ 1/4) : Chain.MildSpeed S F C := by
  by_contra hf
  obtain ⟨n,p,l,u,w,hp,hl,hn,hu,hw,hr,hf'⟩ := mild_unit (zero_le_one.trans hc) hf
  obtain ⟨V,hV,hb⟩ := h.test he n p l hp hl
  have ha (k : ℕ) (hk : k ∈ sites Fin.val (1 : Fin (n+1) → ℝ)) :
      V k ∈ body F C (p k) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact hV _ (Nat.le_of_lt_succ i.isLt)
  have ht := packet_vertex (l := l) (fun _ => zero_le_one) hu hw hc ha
  rw [segmentBill_whole F p l u w V (hn _ le_rfl)] at hb
  simp only [one_mul,one_smul] at ht
  have hs : 0 ≤ ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (hl i) (sq_nonneg _)
  unfold defect at hf'
  rw [← Fin.sum_univ_eq_sum_range] at hr hb hf'
  linarith only [ht,hr,hf',hb,mul_le_mul_of_nonneg_right hd hs]

end UniqueCFT.Rigidity.Velocity.Circuit
end
