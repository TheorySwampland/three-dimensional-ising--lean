module

public import UniqueCFT.Analysis.Rigidity.Velocity.PathSelect
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith

/-! Sorting a finite family on a line and summing the adjacent
Lipschitz inequalities. Equal coordinates are allowed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Finset
open scoped Classical

variable {ι E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {V : ℕ → E} {x : ℕ → ℝ} {L : ℝ}

theorem sorted [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ∃ (n : ℕ) (f : ℕ → ι) (g : ι → ℕ),
      (∀ i, g i ≤ n) ∧ (∀ i, f (g i) = i) ∧ ∀ i < n, x (f i) ≤ x (f (i+1)) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e := (Fintype.equivFinOfCardEq hn).symm
  let u := (Tuple.sort (x ∘ e)).trans e
  let f := fun i => if h : i < n+1 then u ⟨i,h⟩ else u 0
  have hf (i : Fin (n+1)) : f i.val = u i := dite_eq_left i.isLt
  refine ⟨n,f,fun i => (u.symm i).val,fun i => Nat.le_of_lt_succ (u.symm i).isLt,
    fun i => (hf (u.symm i)).trans (u.apply_symm_apply i),?_⟩
  intro i hi
  let a : Fin (n+1) := ⟨i,Nat.lt_succ_of_lt hi⟩
  let b : Fin (n+1) := ⟨i+1,Nat.succ_lt_succ hi⟩
  change x (f a.val) ≤ x (f b.val)
  rw [hf,hf]
  exact Tuple.monotone_sort (x ∘ e) (show a ≤ b from Nat.le_succ _)

theorem linear_bound (hx : ∀ i < n, x i ≤ x (i+1))
    (hv : ∀ i < n, ‖V (i+1)-V i‖ ≤ L*|x (i+1)-x i|)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    ‖V j-V i‖ ≤ L*(x j-x i) ∧ x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hh := ih (Nat.le_of_succ_le hj)
    have hk := hx k hj
    have he := hv k hj
    rw [abs_of_nonneg (sub_nonneg.mpr hk)] at he
    refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ (V k) _).trans ?_,hh.2.trans hk⟩
    linarith only [he,hh.1]

theorem linear_all (hx : ∀ i < n, x i ≤ x (i+1))
    (hv : ∀ i < n, ‖V (i+1)-V i‖ ≤ L*|x (i+1)-x i|)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ‖V i-V j‖ ≤ L*|x i-x j| := by
  rcases le_total j i with h|h
  · obtain ⟨h₁,h₂⟩ := linear_bound hx hv h hi
    rwa [abs_of_nonneg (sub_nonneg.mpr h₂)]
  obtain ⟨h₁,h₂⟩ := linear_bound hx hv h hj
  rwa [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₂)]

variable [InnerProductSpace ℝ E]

theorem line_dist {e : E} (he : ‖e‖ = 1) (x y : ℝ) :
    ‖x • e-y • e‖ = |x-y| := by
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,he,mul_one]

end UniqueCFT.Rigidity.Velocity.Grove
end
