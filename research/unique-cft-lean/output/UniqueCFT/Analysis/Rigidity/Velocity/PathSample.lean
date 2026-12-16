module

public import UniqueCFT.Analysis.Rigidity.Velocity.PathPacket
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCurrent
import Mathlib.Algebra.BigOperators.Fin

/-! Test one small balanced packet at the vertexwise minimizer.
Only the occupied vertices and the initial vertex need a common
sample velocity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Path

open Finset Circuit
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n N : ℕ} {K : ℕ → Set E} {L : ℝ} {p J V : ℕ → E} {w : Fin (n+1) → ℝ}

def Samples (p : ℕ → E) (K : ℕ → Set E) (n N : ℕ) (L : ℝ) : Prop :=
  ∀ s : Finset ℕ, s.card ≤ N+1 → (∀ i ∈ s, i ≤ n) →
    ∃ W : ℕ → E, (∀ i ∈ s, W i ∈ K i) ∧
      ∀ i j, i ∈ s → j ∈ s → ‖W j-W i‖ ≤ L*‖p j-p i‖

def minimize (K : ℕ → Set E) (J V : ℕ → E) (n : ℕ) : Prop :=
  ∀ i ≤ n, ∀ x ∈ K i, ⟪J i,V i⟫ ≤ ⟪J i,x⟫

private def atom (J : ℕ → E) (w : Fin (n+1) → ℝ) (i : ℕ) :=
  if hi : i < n+1 then w ⟨i,hi⟩ • J i else 0

private theorem atom_val (J : ℕ → E) (w : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    atom J w i.val = w i • J i.val := dite_eq_left i.isLt

theorem Samples.packet (hs : Samples p K n N L) (hL : 0 ≤ L)
    (hm : minimize K J V n) (hw : ∀ i, 0 ≤ w i) (hk : size w ≤ N)
    (hz : net (fun i => J i.val) w = 0) :
    (∑ i : Fin (n+1), w i * ⟪J i.val,V i.val⟫) ≤
      L * cost (fun k => ‖p (k+1)-p k‖) n Fin.val (fun i => J i.val) w := by
  let t := univ.filter fun i => w i ≠ 0
  let s := insert 0 (t.image Fin.val)
  have hc : s.card ≤ N+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hk) _)
  have he : ∀ i ∈ s, i ≤ n := by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact Nat.zero_le _
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact Nat.le_of_lt_succ j.isLt
  obtain ⟨W,hW,hw'⟩ := hs s hc he
  have h₀ : (∑ i ∈ range (n+1), atom J w i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [atom_val]
    exact hz
  have hJ (i : ℕ) (hi : i ≤ n) (h : i ∉ s) : atom J w i = 0 := by
    let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    have hx : w j = 0 := by
      by_contra hn
      exact h (mem_insert_of_mem (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩))
    rw [show atom J w i = _ from atom_val J w j,hx,zero_smul]
  have hh := packet_lip hL h₀ (A := fun i => i ∈ s) (mem_insert_self _ _) hJ hw'
  rw [← Fin.sum_univ_eq_sum_range] at hh
  simp only [atom_val,real_inner_smul_left] at hh
  have hf : cost (fun k => ‖p (k+1)-p k‖) n Fin.val (fun i => J i.val) w =
      fare p (atom J w) n := by
    rw [← cost_path]
    simp only [cost,flow,atom_val,Pi.one_apply,one_smul]
  rw [hf]
  refine le_trans (sum_le_sum fun i _ => ?_) hh
  by_cases hn : w i = 0
  · simp only [hn,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (hm i.val (Nat.le_of_lt_succ i.isLt) _
    (hW _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hn⟩))))) (hw i)

end UniqueCFT.Rigidity.Velocity.Path
end
