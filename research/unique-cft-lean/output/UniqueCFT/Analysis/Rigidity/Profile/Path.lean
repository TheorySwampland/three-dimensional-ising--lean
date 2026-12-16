module

public import UniqueCFT.Analysis.Rigidity.Profile.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the coordinate differences along a forward lattice path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V]
    {x y z : Grid ι} {i : ι} {m n : ℕ} {l : List ι} {C : ℝ} {f : Grid ι → V}

theorem axis_sum (f : Grid ι → V) (i : ι) (x : Grid ι) (m : ℕ) :
    f (x + m • step i) - f x =
      ∑ a ∈ Finset.range m, (f (x + a • step i + step i) - f (x + a • step i)) := by
  simpa only [succ_nsmul,←add_assoc,zero_smul,add_zero] using
    (Finset.sum_range_sub (fun a => f (x + a • step i)) m).symm

theorem axis_bound (h : ∀ a < m, ‖f (x+a • step i + step i) - f (x+a • step i)‖ ≤ C) :
    ‖f (x+m • step i) - f x‖ ≤ m*C := by
  rw [axis_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a ha =>
    h a (Finset.mem_range.mp ha)).trans_eq ?_)
  simp

def patch (x y : Grid ι) (s : Finset ι) : Grid ι := fun j => if j ∈ s then y j else x j

theorem Block.stage (h : Block m x y) {s : Finset ι} {i : ι} (hi : i ∉ s)
    (ha : n ≤ (y i - x i).toNat) : Block m x (patch x y s + n • step i) := by
  intro j
  obtain ⟨hl,hu⟩ := h j
  by_cases he : j = i
  · subst j
    simp only [Pi.add_apply,Pi.smul_apply]
    simp [patch,hi,step]
    omega
  simp only [Pi.add_apply,patch,Pi.smul_apply,step,ite_eq_right he,smul_zero,add_zero]
  split <;> omega

theorem Block.insert_eq (h : Block m x y) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    patch x y (insert i s) = patch x y s + (y i - x i).toNat • step i := by
  funext j
  by_cases he : j = i
  · subst j
    simp only [patch,Finset.mem_insert,true_or,ite_eq_left trivial,ite_eq_right hi,
      Pi.add_apply,Pi.smul_apply,step]
    simp only [nsmul_eq_mul,mul_one]
    have := (h i).1
    omega
  simp [patch,he,step]

theorem Block.jump (h : Block m x y) (hc : 0 ≤ C)
    (hd : ∀ i z, Block m x z → ‖f (z+step i)-f z‖ ≤ C) (s : Finset ι) :
    ‖f (patch x y s) - f x‖ ≤ s.card*(m*C) := by
  induction s using Finset.induction_on with
  | empty => simp [show patch x y ∅ = x by funext j; simp [patch]]
  | @insert i s hi ih =>
    rw [h.insert_eq hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have hn : (y i - x i).toNat ≤ m := by
      have := (h i).2
      omega
    have ha := axis_bound (x := patch x y s) (i := i) (m := (y i-x i).toNat)
      (f := f) fun a ha => hd i _ (h.stage hi ha.le)
    rw [add_comm (_ * _) (_ * _)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f (patch x y s)) _).trans
      (add_le_add (ha.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc)) ih)

theorem Block.bound [Fintype ι] (h : Block m x y) (hc : 0 ≤ C)
    (hd : ∀ i z, Block m x z → ‖f (z+step i)-f z‖ ≤ C) :
    ‖f y - f x‖ ≤ Fintype.card ι*(m*C) := by
  simpa [show patch x y Finset.univ = y by funext j; simp [patch]] using h.jump hc hd Finset.univ

end UniqueCFT.Rigidity.Profile
end
