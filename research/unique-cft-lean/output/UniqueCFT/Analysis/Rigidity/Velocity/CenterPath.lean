module

public import UniqueCFT.Analysis.Rigidity.Velocity.CenterStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Along a finite path the pointwise errors are measured from the
nearest anchor. The cost of switching anchors on each edge is uniform
over the length of the path and the number of possible anchors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Nearby

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {v : E → E} {m δ : ℝ} {p : ℕ → E} {r : ℕ → ℝ} {n : ℕ}

private theorem fields (hδ : 0 ≤ δ) (hp : ∀ i ≤ n, p i ∈ S)
    (hr : ∀ i ≤ n, 0 ≤ r i) (hd : ∀ i < n, r i ≤ r (i+1)+‖p (i+1)-p i‖)
    (h : ∀ i ≤ n, ∃ W, Nearby S v m δ (r i) (p i) W) :
    ∃ W : ℕ → E → E, (∀ i ≤ n, Nearby S v m δ (2*r i) (p i) (W i)) ∧
      ∀ i < n, ‖W (i+1) (p (i+1))-W i (p (i+1))‖ ≤ 9*δ*‖p (i+1)-p i‖ := by
  induction n with
  | zero =>
    obtain ⟨U,hU⟩ := h 0 le_rfl
    refine ⟨fun _ => U,fun i hi => ?_,fun i hi => False.elim ((Nat.not_lt_zero _) hi)⟩
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hU.double hδ (hr _ le_rfl)
  | succ n ih =>
    obtain ⟨W,hW,hW'⟩ := ih (fun i hi => hp i (Nat.le_succ_of_le hi))
      (fun i hi => hr i (Nat.le_succ_of_le hi))
      (fun i hi => hd i (Nat.lt_succ_of_lt hi))
      (fun i hi => h i (Nat.le_succ_of_le hi))
    obtain ⟨U,hU⟩ := h _ le_rfl
    obtain ⟨T,hT,hT'⟩ := (hW n le_rfl).move hU (hp _ le_rfl) hδ (hr _ le_rfl)
      (hd n (Nat.lt_succ_self _))
    refine ⟨fun i => if i ≤ n then W i else T,fun i hi => ?_,fun i hi => ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl|hlt
      · simpa only [ite_eq_right (show ¬ n+1 ≤ n from Nat.not_succ_le_self _)] using hT
      simpa only [ite_eq_left (Nat.le_of_lt_succ hlt)] using hW _ (Nat.le_of_lt_succ hlt)
    simp only [ite_eq_left (Nat.le_of_lt_succ hi)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · simpa only [ite_eq_right (show ¬ i+1 ≤ i from Nat.not_succ_le_self _)] using hT'
    rw [ite_eq_left (show i+1 ≤ n from hlt)]
    exact hW' _ hlt

theorem path (hδ : 0 ≤ δ) (hp : ∀ i ≤ n, p i ∈ S)
    (hr : ∀ i ≤ n, 0 ≤ r i) (hd : ∀ i < n, r i ≤ r (i+1)+‖p (i+1)-p i‖)
    (h : ∀ i ≤ n, ∃ W, Nearby S v m δ (r i) (p i) W) :
    ∃ U : ℕ → E, (∀ i ≤ n, ‖U i-v (p i)‖ ≤ 2*δ*r i) ∧
      ∀ i < n, (m-9*δ)*‖p (i+1)-p i‖^2 ≤ ⟪p (i+1)-p i,U (i+1)-U i⟫ := by
  obtain ⟨W,hW,hW'⟩ := fields hδ hp hr hd h
  refine ⟨fun i => W i (p i),fun i hi => ?_,fun i hi => ?_⟩
  · have he := (hW i hi).bound _ (hp i hi)
    rwa [sub_self,norm_zero,add_zero,← mul_assoc,mul_comm δ] at he
  have he := (abs_real_inner_le_norm (p (i+1)-p i) _).trans
    (mul_le_mul_of_nonneg_left (hW' i hi) (norm_nonneg _))
  have hm := (hW i hi.le).mono (p i) (p (i+1))
  rw [inner_sub_right] at he hm ⊢
  linarith only [(abs_le.mp he).1,hm]

end UniqueCFT.Rigidity.Velocity.Nearby
end
