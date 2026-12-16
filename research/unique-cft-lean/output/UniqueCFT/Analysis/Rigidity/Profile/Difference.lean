module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Count
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! A list of directions describes a mixed difference on the integer
grid. Long mixed differences always contain a prescribed number of
repetitions of a single coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

abbrev Grid (ι : Type*) := ι → ℤ
abbrev Point (ι : Type*) := ι → ℝ

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V]
    {x y z : Grid ι} {m n : ℕ} {l k : List ι}

def step (i : ι) : Grid ι := fun j => if j = i then 1 else 0

def Block (m : ℕ) (x y : Grid ι) : Prop := ∀ i, x i ≤ y i ∧ y i ≤ x i + m

omit [DecidableEq ι] in
theorem Block.refl (m : ℕ) (x : Grid ι) : Block m x x := fun _ => ⟨le_rfl,by omega⟩

omit [DecidableEq ι] in
theorem Block.mono (h : Block m x y) (hle : m ≤ n) : Block n x y := by
  intro i
  exact ⟨(h i).1,(h i).2.trans (by omega)⟩

omit [DecidableEq ι] in
theorem Block.trans (h : Block m x y) (h' : Block n y z) : Block (m+n) x z := by
  intro i
  obtain ⟨ha,hb⟩ := h i
  obtain ⟨hc,hd⟩ := h' i
  exact ⟨ha.trans hc,by omega⟩

theorem Block.axis (x : Grid ι) (i : ι) (m : ℕ) : Block m x (x + m • step i) := by
  intro j
  simp only [Pi.add_apply,Pi.smul_apply,step]
  split <;> simp

theorem Block.next (x : Grid ι) (i : ι) : Block 1 x (x + step i) := by
  simpa only [one_smul] using Block.axis x i 1

def diff : List ι → (Grid ι → V) → Grid ι → V
  | [],f => f
  | i::l,f => fun x => diff l f (x + step i) - diff l f x

theorem diff_cons (i : ι) (l : List ι) (f : Grid ι → V) (x : Grid ι) :
    diff (i::l) f x = diff l f (x+step i) - diff l f x := rfl

theorem diff_append (l k : List ι) (f : Grid ι → V) :
    diff (l ++ k) f = diff l (diff k f) := by
  induction l with
  | nil => rfl
  | cons i l ih => funext x; rw [List.cons_append,diff_cons,ih]; rfl

theorem diff_perm (h : l.Perm k) (f : Grid ι → V) : diff l f = diff k f := by
  induction h with
  | nil => rfl
  | cons i h ih => funext x; rw [diff_cons,ih]; rfl
  | swap i j l =>
    funext x
    simp only [diff_cons]
    rw [add_right_comm x (step j) (step i)]
    abel
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem diff_sub (l : List ι) (f g : Grid ι → V) :
    diff l (fun x => f x - g x) = fun x => diff l f x - diff l g x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [diff_cons,ih]
    abel

theorem diff_sum {κ : Type*} (l : List ι) (s : Finset κ) (f : κ → Grid ι → V) :
    diff l (fun x => ∑ a ∈ s, f a x) = fun x => ∑ a ∈ s, diff l (f a) x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [diff_cons,ih,Finset.sum_sub_distrib]

theorem diff_bound (l : List ι) {f : Grid ι → V} {C : ℝ}
    (h : ∀ y, Block l.length x y → ‖f y‖ ≤ C) : ‖diff l f x‖ ≤ 2^l.length*C := by
  induction l generalizing x with
  | nil => simpa only [diff,List.length_nil,pow_zero,one_mul] using h x (Block.refl _ _)
  | cons i l ih =>
    rw [diff_cons,List.length_cons,pow_succ]
    have h₁ := ih (x := x + step i) fun y hy => h y (by
      rw [List.length_cons,add_comm]
      exact (Block.next x i).trans hy)
    have h₂ := ih (x := x) fun y hy => h y (hy.mono (by simp))
    exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂])

theorem repeated [Fintype ι] (h : Fintype.card ι * m < l.length) :
    ∃ (i : ι) (k : List ι), l.Perm (k ++ List.replicate m i) := by
  have hu : ∑ i, l.count i = l.length := by
    simpa using Multiset.sum_count_eq_card (m := (l : Multiset ι))
      (s := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have he : ∃ i, m ≤ l.count i := by
    by_contra! ht
    exact h.not_ge (hu.symm.trans_le
      ((Finset.sum_le_sum fun i _ => (ht i).le).trans_eq (by simp)))
  obtain ⟨i,hi⟩ := he
  have hc : ∀ a, (List.replicate m i).count a ≤ l.count a := by
    intro a
    by_cases ha : i = a
    · subst a; simpa using hi
    simp [List.count_replicate,ha]
  exact ⟨i,_,(List.subperm_append_diff_self_of_count_le (fun a _ => hc a)).symm.trans List.perm_append_comm⟩

end UniqueCFT.Rigidity.Profile
end
