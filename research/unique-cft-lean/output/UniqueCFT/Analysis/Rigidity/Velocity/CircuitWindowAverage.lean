module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitWindowChain
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPrefix
public import UniqueCFT.Analysis.Rigidity.Velocity.RefineShape
import Mathlib.Analysis.Convex.Combination

/-! Each constituent of a segment can use its own velocity.
At a shared endpoint it is enough that the velocities with positive
weights lie in a single prescribed ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n a b m : ℕ} {p A : ℕ → E} {l : ℕ → ℝ} {C e : ℝ} {F : E → ℝ}
    {u : Fin m → Fin (n+1) → ℝ} {V : Fin m → ℕ → E}

def average (u : Fin m → Fin (n+1) → ℝ) (V : Fin m → ℕ → E) (i : ℕ) : E :=
  if hi : i < n+1 then ∑ j, u j ⟨i,hi⟩ • V j i else 0

theorem average_apply (u : Fin m → Fin (n+1) → ℝ) (V : Fin m → ℕ → E)
    (i : Fin (n+1)) : average u V i = ∑ j, u j i • V j i :=
  dite_eq_left i.isLt

private theorem in_sites {w : Fin (n+1) → ℝ} {i : Fin (n+1)} (hi : w i ≠ 0) :
    (i:ℕ) ∈ sites Fin.val w :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem average_mem {K : Set E} (hc : Convex ℝ K)
    (hu : ∀ j i, 0 ≤ u j i) (hw : ∀ i, ∑ j, u j i = 1) {i : ℕ} (hi : i ≤ n)
    (hV : ∀ j, i ∈ sites Fin.val (u j) → V j i ∈ K) : average u V i ∈ K := by
  let a : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  let S := univ.filter (fun j => u j a ≠ 0)
  have hs : ∑ j ∈ S, u j a = 1 := by
    refine Eq.trans ?_ (hw a)
    exact sum_subset (filter_subset _ _) fun j hj h => Classical.byContradiction
      fun h' => h (mem_filter.mpr ⟨hj,h'⟩)
  have he : average u V i = ∑ j ∈ S, u j a • V j i := by
    rw [average,dite_eq_left (Nat.lt_succ_of_le hi)]
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj h
    have hh : u j a = 0 := Classical.byContradiction fun h' => h (mem_filter.mpr ⟨hj,h'⟩)
    rw [hh,zero_smul]
  rw [he]
  exact hc.sum_mem (fun j _ => hu j _) hs (fun j hj => hV j (in_sites (mem_filter.mp hj).2))

theorem average_close (hu : ∀ j i, 0 ≤ u j i) (hw : ∀ i, ∑ j, u j i = 1)
    {i : ℕ} (hi : i ≤ n) {z : E}
    (hV : ∀ j, i ∈ sites Fin.val (u j) → ‖V j i-z‖ ≤ e) : ‖average u V i-z‖ ≤ e := by
  rw [←dist_eq_norm]
  exact average_mem (convex_closedBall z e) hu hw hi fun j hj =>
    Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hV j hj)

theorem average_bill (p : ℕ → E) (l : ℕ → ℝ) (a b : ℕ)
    (u : Fin m → Fin (n+1) → ℝ) (V : Fin m → ℕ → E) :
    segmentBill p l n a b (average u V) =
      ∑ j, ∑ i : Fin (n+1), ⟪u j i • segment p l a b i,V j i⟫ := by
  rw [segmentBill,←Fin.sum_univ_eq_sum_range,sum_comm (s := (univ : Finset (Fin m)))]
  refine sum_congr rfl fun i _ => ?_
  rw [average_apply,inner_sum]
  exact sum_congr rfl fun j _ => by rw [real_inner_smul_left,real_inner_smul_right]

theorem average_window (hab : a ≤ b) (hn : b ≤ n)
    (hu : ∀ j i, 0 ≤ u j i) (hw : ∀ i, ∑ j, u j i = 1)
    (hb : ∀ j, ∀ i ∈ Icc a b, i ∈ sites Fin.val (u j) → V j i ∈ body F C (p i))
    (h₁ : ∀ j, a ∈ sites Fin.val (u j) → ‖V j a-A a‖ ≤ e)
    (h₂ : ∀ j, b ∈ sites Fin.val (u j) → ‖V j b-A b‖ ≤ e)
    {D : ℝ} (hd : (∑ j, ∑ i : Fin (n+1), ⟪u j i • segment p l a b i,V j i⟫) ≤ D) :
    ∃ W : ℕ → E, (∀ i ∈ Icc a b, W i ∈ body F C (p i)) ∧
      ‖W a-A a‖ ≤ e ∧ ‖W b-A b‖ ≤ e ∧ segmentBill p l n a b W ≤ D :=
  ⟨average u V,fun i hi => average_mem (body_convex F C _) hu hw
    ((mem_Icc.mp hi).2.trans hn) (fun j => hb j i hi),average_close hu hw (hab.trans hn) h₁,
    average_close hu hw hn h₂,(average_bill p l a b u V).trans_le hd⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
