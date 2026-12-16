module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitBasic
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitReserve
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSpan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! A family of steep packets with locations in a given interval.
The unassigned weights are moved to the right endpoint. At a join,
only the left unassigned net charge has to cross the interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E Y J : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : E →ₗ[ℝ] Y} {L : E →ₗ[ℝ] ℝ} {K : ℝ}


def Packed (P : E →ₗ[ℝ] Y) (L : E →ₗ[ℝ] ℝ) (K : ℝ)
    (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ)
    (a b : ℕ) (r : ι → ℝ) (D : ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ ∃ (J : Type) (_ : Fintype J)
    (u : J → ι → ℝ) (t : J → ℕ),
    (∀ j i, 0 ≤ u j i) ∧ w = r + ∑ j, u j ∧
    (∀ j, t j ∈ Icc a b) ∧ (∀ j, steep P L K (net v (u j))) ∧
    move d n z v r b + (∑ j, move d n z v (u j) (t j)) ≤ D

variable {d : ℕ → ℝ} {n a b : ℕ} {z : ι → ℕ} {v : ι → E}
    {w r : ι → ℝ} {D : ℝ}

theorem Packed.empty (hw : ∀ i, 0 ≤ w i) :
    Packed P L K d n z v w a b w (move d n z v w b) := by
  refine ⟨hw,Empty,inferInstance,Empty.elim,Empty.elim,
    fun i => i.elim,by simp,fun i => i.elim,fun i => i.elim,by simp⟩

theorem Packed.mono (h : Packed P L K d n z v w a b r D)
    {M C : ℝ} (hm : M ≤ K) (hc : D ≤ C) :
    Packed P L M d n z v w a b r C := by
  obtain ⟨h₀,J,hJ,u,t,hu,he,ht,hg,hb⟩ := h
  exact ⟨h₀,J,hJ,u,t,hu,he,ht,fun j => (hg j).weaken hm,hb.trans hc⟩

theorem Packed.join {l q : ℕ} {w' r' : ι → ℝ} {D' : ℝ}
    (h : Packed P L K d n z v w a l r D)
    (h' : Packed P L K d n z v w' q b r' D')
    (hd : ∀ k, 0 ≤ d k) (ha : a ≤ l) (hl : l ≤ q) (hq : q ≤ b) (hb : b ≤ n) :
    Packed P L K d n z v (w+w') a b (r+r')
      (D+D'+span d a b*‖net v r‖) := by
  obtain ⟨h₀,J,hJ,u,t,hu,he,ht,hg,hc⟩ := h
  obtain ⟨h₀',I,hI,u',t',hu',he',ht',hg',hc'⟩ := h'
  have hlb := hl.trans hq
  have haq := ha.trans hl
  refine ⟨fun i => add_nonneg (h₀ i) (h₀' i),J ⊕ I,inferInstance,
    Sum.elim u u',Sum.elim t t',?_,?_,?_,?_,?_⟩
  · rintro (j|j)
    · exact hu j
    exact hu' j
  · rw [Fintype.sum_sum_type,he,he']
    simp only [Sum.elim_inl,Sum.elim_inr]
    abel
  · rintro (j|j)
    · exact mem_Icc.mpr ⟨(mem_Icc.mp (ht j)).1,(mem_Icc.mp (ht j)).2.trans hlb⟩
    exact mem_Icc.mpr ⟨haq.trans (mem_Icc.mp (ht' j)).1,(mem_Icc.mp (ht' j)).2⟩
  · rintro (j|j)
    · exact hg j
    exact hg' j
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  have hm := move_change (fun k _ => hd k) hb
    (mem_Icc.mpr ⟨ha.trans hlb,le_refl b⟩) (mem_Icc.mpr ⟨ha,hlb⟩) z v r
  linarith only [hc,hc',hm,move_add hd n z v r r' b]

end UniqueCFT.Rigidity.Velocity.Circuit
end
