module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitAxis
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitExtra
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTelescope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

/-! The geometric packet criterion holds for currents confined to
orthogonal axes apart from a bounded number of exceptional vertices.
The frame and exceptional vertices may depend on the path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem prefix_of_alignment {n : ℕ} {p : ℕ → E} {v : Fin (n+1) → E}
    {w : Fin (n+1) → ℝ} (h : ∀ k < n, 0 ≤ ⟪flow Fin.val v w k,p (k+1)-p k⟫) :
    Prefix p Fin.val v w := by
  intro _ _
  refine sum_nonneg fun q hq => ?_
  have hg := (mem_filter.mp hq).1
  have hab := (mem_filter.mp hg).2.1.le
  obtain ⟨i,_,hi⟩ := mem_image.mp (mem_product.mp (mem_filter.mp hg).1).2
  have hn : q.2 ≤ n := hi ▸ Nat.le_of_lt_succ i.isLt
  have he : p q.2-p q.1 = ∑ k ∈ Ico q.1 q.2, (p (k+1)-p k) := by
    rw [sum_Ico_eq_sub _ hab,sum_range_sub p,sum_range_sub p]
    abel
  rw [he,inner_sum]
  refine sum_nonneg fun k hk => ?_
  rw [← gap_flow hg hk]
  exact h k ((mem_Ico.mp hk).2.trans_le hn)

theorem axis_current (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Type) [Fintype R] (q : ℕ) :
    ∃ N : ℕ, ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ),
      l n = 0 → (∀ i, 0 ≤ l i) →
      let J := fun i : Fin (n+1) => current F p l b a i
      ∀ (B : OrthonormalBasis R ℝ E) (σ : Fin (n+1) → R) (u : Fin q → Fin (n+1)),
      (∀ r i, ⟪B r,J i⟫ ≠ 0 → r = σ i ∨ i ∈ Set.range u) →
      ∃ (m : ℕ) (w : Fin m → Fin (n+1) → ℝ),
        (∀ j i, 0 ≤ w j i) ∧ (∀ i, ∑ j, w j i = 1) ∧ (∀ j, size (w j) ≤ N) ∧
        (∀ j, net J (w j) = 0) ∧
        (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (w j)) ≤
          Fintype.card R * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 ∧
        ∀ j, Prefix p Fin.val J (w j) := by
  obtain ⟨N,hN⟩ := axis_split E R q
  refine ⟨N,?_⟩
  intro F p l b a n hl hℓ J B σ u he
  have hn : net J 1 = 0 := (net_path _ n).trans (current_zero F p b a hl)
  obtain ⟨m,w,hw,hs,hc,hnet,hb,ha,_⟩ := hN Fin.val J B σ u hn he
  refine ⟨m,w,hw,hs,hc,hnet,?_,fun j => prefix_of_alignment (fun k hk => ?_)⟩
  · refine (uniform_cost (n := n) (fun k _ => hb k) (fun i => norm_nonneg _)).trans_eq ?_
    rw [← fare_current F p b a hℓ,← cost_path]
  have hf : flow Fin.val J 1 k = l k • (p (k+1)-p k) :=
    (flow_path (current F p l b a) hk.le).trans (current_sum _ _ _ _ _ _)
  rcases (hℓ k).eq_or_lt with hz|hp
  · have hg := (single_le_sum (f := fun t => ‖flow Fin.val J (w t) k‖)
      (fun _ _ => norm_nonneg _) (mem_univ j)).trans (hb k)
    rw [hf,← hz,zero_smul,norm_zero,mul_zero,norm_le_zero_iff] at hg
    rw [hg,inner_zero_left]
  have hg := ha j k
  rw [hf,real_inner_smul_right] at hg
  exact nonneg_of_mul_nonneg_right hg hp

theorem axis_line [FiniteDimensional ℝ E] (B : OrthonormalBasis (Fin 1) ℝ E) :
    PrefixCurrent E := by
  obtain ⟨N,hN⟩ := axis_current E (Fin 1) 0
  exact ⟨N,_,Nat.cast_nonneg _,fun F p l b a n hl hℓ =>
    hN F p l b a n hl hℓ B (fun _ => 0) Fin.elim0
      (fun _ _ _ => Or.inl (Subsingleton.elim _ _))⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
