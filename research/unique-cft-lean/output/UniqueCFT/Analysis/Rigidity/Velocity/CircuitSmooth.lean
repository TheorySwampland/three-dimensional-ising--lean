module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapTime
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitBasic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Replacing a path by a uniformly close path with shorter edges
does not increase the total work of the original tension. At each
scale, only long gaps pay for the discrepancy in the short work. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {n : ℕ} {p V : ℕ → E} {J : Fin (n+1) → E} {s : ℝ}
    {w : Fin (n+1) → ℝ} {u : ι → Fin (n+1) → ℝ}

def shortWork (s : ℝ) (p V : ℕ → E) (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) :=
  ∑ q ∈ (gaps (sites Fin.val w)).filter (fun q => duration p q ≤ s),
    ⟪flow Fin.val J w q.1,chord V q⟫

def longFee (s : ℝ) (p : ℕ → E) (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) :=
  ∑ q ∈ (gaps (sites Fin.val w)).filter (fun q => s < duration p q),
    2*s*‖flow Fin.val J w q.1‖

def edgeWork (V : ℕ → E) (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) :=
  ∑ k ∈ range n, ⟪flow Fin.val J w k,V (k+1)-V k⟫

theorem edgeWork_gaps (V : ℕ → E) (hw : net J w = 0) :
    edgeWork V J w = ∑ q ∈ gaps (sites Fin.val w),
      ⟪flow Fin.val J w q.1,chord V q⟫ := by
  rw [edgeWork,← gap_telescope (fun i => Nat.le_of_lt_succ i.isLt) hw
    (fun k a => ⟪a,V (k+1)-V k⟫) (by simp)]
  refine sum_congr rfl fun q hq => ?_
  rw [←inner_sum,sum_Ico_eq_sub _ (mem_filter.mp hq).2.1.le,
    sum_range_sub V,sum_range_sub V,chord]
  congr 1
  abel

theorem shortWork_close (hw : net J w = 0) (h : ∀ i ≤ n, ‖V i-p i‖ ≤ s) :
    shortWork s p V J w - shortWork s p p J w ≤
      edgeWork V J w - edgeWork p J w + longFee s p J w := by
  rw [edgeWork_gaps V hw,edgeWork_gaps p hw,shortWork,shortWork,longFee,
    sum_filter,sum_filter,sum_filter,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rcases le_or_gt (duration p q) s with ht|ht
  · rw [ite_eq_left ht,ite_eq_left ht,ite_eq_right ht.not_gt,add_zero]
  rw [ite_eq_right ht.not_ge,ite_eq_right ht.not_ge,ite_eq_left ht,sub_self]
  have he : q.2 ≤ n := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_product.mp (mem_filter.mp hq).1).2
    exact hi ▸ Nat.le_of_lt_succ i.isLt
  have hf := (mem_filter.mp hq).2.1.le.trans he
  have hd : ‖chord V q-chord p q‖ ≤ 2*s := by
    rw [chord,chord,sub_sub_sub_comm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h _ he) (h _ hf))
  have ha := (abs_real_inner_le_norm (flow Fin.val J w q.1) _).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [inner_sub_right,mul_comm] at ha
  linarith only [(abs_le.mp ha).1]

theorem edgeWork_sum (h : ∀ i, ∑ j, u j i = 1) (V : ℕ → E) :
    ∑ j, edgeWork V J (u j) = edgeWork V J 1 := by
  have he : (∑ j, u j) = 1 := by funext i; simp only [Finset.sum_apply,Pi.one_apply,h]
  unfold edgeWork
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [← sum_inner,← flow_sum,he]

theorem smooth_short (hu : ∀ i, ∑ j, u j i = 1) (hw : ∀ j, net J (u j) = 0)
    (h : ∀ i ≤ n, ‖V i-p i‖ ≤ s)
    (he : ∀ k < n, ‖V (k+1)-V k‖ ≤ ‖p (k+1)-p k‖)
    (ht : ∀ k < n, ∃ l ≥ (0:ℝ), flow Fin.val J 1 k = l • (p (k+1)-p k)) :
    (∑ j, shortWork s p V J (u j)) ≤
      (∑ j, shortWork s p p J (u j)) + ∑ j, longFee s p J (u j) := by
  have hb : edgeWork V J 1 ≤ edgeWork p J 1 := by
    refine sum_le_sum fun k hk => ?_
    obtain ⟨l,hl,ht'⟩ := ht k (mem_range.mp hk)
    rw [ht',real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,sq]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (he k (mem_range.mp hk)) (norm_nonneg _))) hl
  have hv := sum_le_sum (s := univ) fun j _ => shortWork_close (hw j) h
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,edgeWork_sum hu,edgeWork_sum hu] at hv
  linarith only [hb,hv]

end UniqueCFT.Rigidity.Velocity.Circuit
end
