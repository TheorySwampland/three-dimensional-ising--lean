module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For any pair of points the joint bound only increases if
one of the two weights is positive. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L M m a b D K A : ℝ} {x y u v z : E}

structure Bound (L m K A : ℝ) (x y u v : E) (a b : ℝ) : Prop where
  left : a ∈ Icc (0:ℝ) A
  right : b ∈ Icc (0:ℝ) A
  diff : |b-a| ≤ A*K*‖y-x‖
  incr : Increment L (m-A*K) x y u v

namespace Bound

theorem initial (h : Increment L m x y u v) (hl : L ≤ M) (hk : 0 ≤ K) (hd : 0 ≤ D) :
    Bound M m K D x y u v D D := by
  refine ⟨⟨hd,le_rfl⟩,⟨hd,le_rfl⟩,?_,(h.raise hl).weaken (mul_nonneg hd hk)⟩
  rw [sub_self,abs_zero]
  exact mul_nonneg (mul_nonneg hd hk) (norm_nonneg _)

theorem skip (h : Bound L m K A x y u v a b) (p : Pass E)
    (hl : L ≤ M) (ht : ¬(0 < p.weight x ∨ 0 < p.weight y)) :
    Bound M m K A x y (p.trim x a u) (p.trim y b v)
      (a+p.allowance x a) (b+p.allowance y b) := by
  have hx := ((p.bounds x).1.antisymm (le_of_not_gt (fun hx => ht (.inl hx)))).symm
  have hy := ((p.bounds y).1.antisymm (le_of_not_gt (fun hy => ht (.inr hy)))).symm
  rw [p.trim_zero hx,p.trim_zero hy,allowance,allowance,hx,hy,zero_mul,zero_mul,add_zero,add_zero]
  exact ⟨h.left,h.right,h.diff,h.incr.raise hl⟩

private theorem extra {s d : ℝ} (ha : s ∈ Icc (0:ℝ) A) (hd : d ∈ Icc (0:ℝ) s) :
    s+d ∈ Icc (0:ℝ) (3*A) :=
  ⟨add_nonneg ha.1 hd.1,by linarith only [ha.1,ha.2,hd.2]⟩

theorem update (h : Bound L m K A x y u v a b) (p : Pass E)
    (hl : L ≤ p.slope) (hu : p.slope ≤ M)
    (hw : |p.weight y-p.weight x| ≤ K*‖y-x‖) :
    Bound M m K (3*A) x y (p.trim x a u) (p.trim y b v)
      (a+p.allowance x a) (b+p.allowance y b) := by
  have hh := p.allowance_change h.left.1 h.left.2 hw h.diff
  refine ⟨extra h.left (p.allowance_mem _ h.left.1),
    extra h.right (p.allowance_mem _ h.right.1),?_,?_⟩
  · rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add h.diff hh).trans_eq (by ring))
  rw [show m-3*A*K = m-A*K-2*A*K by ring]
  exact (p.trim_increment h.incr hl h.left.1 h.right.1 hh).raise hu

end Bound

variable {ι : Type*}

def activePair (p : ι → Pass E) (s : Finset ι) (x y : E) :=
  s.filter (fun i => 0 < (p i).weight x ∨ 0 < (p i).weight y)

def budget (p : ι → Pass E) (s : Finset ι) (D : ℝ) (x y : E) :=
  3^(activePair p s x y).card*D

theorem Bound.add_pass {p : ι → Pass E} {s : Finset ι} {i : ι}
    (h : Bound (p i).slope m K (budget p s D x y) x y u v a b)
    (hi : i ∉ s) (hu : (p i).slope ≤ M)
    (hw : |(p i).weight y-(p i).weight x| ≤ K*‖y-x‖) :
    Bound M m K (budget p (insert i s) D x y) x y
      ((p i).trim x a u) ((p i).trim y b v)
      (a+(p i).allowance x a) (b+(p i).allowance y b) := by
  have hs : i ∉ activePair p s x y := fun hn => hi (Finset.mem_filter.mp hn).1
  by_cases he : 0 < (p i).weight x ∨ 0 < (p i).weight y
  · have ha : activePair p (insert i s) x y = insert i (activePair p s x y) := by
      rw [activePair,Finset.filter_insert,ite_eq_left he]
      rfl
    rw [budget,ha,Finset.card_insert_of_notMem hs,pow_succ',mul_assoc]
    exact h.update _ le_rfl hu hw
  have ha : activePair p (insert i s) x y = activePair p s x y := by
    rw [activePair,Finset.filter_insert,ite_eq_right he]
    rfl
  rw [budget,ha]
  exact h.skip _ hu he

end UniqueCFT.Rigidity.Velocity.Pass
end
