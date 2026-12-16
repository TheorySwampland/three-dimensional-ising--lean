module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted sup norm bounds used by the angular extension.
A common factor may vanish, so all estimates are homogeneous. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Envelope

variable {ι : Type*} {B : Finset ι} {m D K x y u v a b : ℝ}

theorem sup (hb : B.Nonempty) (hm : 0 ≤ m) {f g : ι → ℝ}
    (h : ∀ i ∈ B, m * |f i-g i| ≤ D) :
    m * |B.sup' hb f - B.sup' hb g| ≤ D := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hb f
  obtain ⟨j,hj,hf⟩ := Finset.exists_mem_eq_sup' hb g
  have hi' : g i ≤ g j := hf ▸ Finset.le_sup' g hi
  have hj' : f j ≤ f i := he ▸ Finset.le_sup' f hj
  have hl : |f i-g j| ≤ max |f i-g i| |f j-g j| := by
    rw [abs_le]
    constructor
    · linarith only [neg_abs_le (f j-g j),le_max_right |f i-g i| |f j-g j|,hj']
    linarith only [le_abs_self (f i-g i),le_max_left |f i-g i| |f j-g j|,hi']
  rw [he,hf]
  refine (mul_le_mul_of_nonneg_left hl hm).trans ?_
  rw [mul_max_of_nonneg _ _ hm]
  exact max_le (h i hi) (h j hj)

theorem inf (hb : B.Nonempty) (hm : 0 ≤ m) {f g : ι → ℝ}
    (h : ∀ i ∈ B, m * |f i-g i| ≤ D) :
    m * |B.inf' hb f - B.inf' hb g| ≤ D := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hb f
  obtain ⟨j,hj,hf⟩ := Finset.exists_mem_eq_inf' hb g
  have hi' : g j ≤ g i := hf ▸ Finset.inf'_le g hi
  have hj' : f i ≤ f j := he ▸ Finset.inf'_le f hj
  have hl : |f i-g j| ≤ max |f i-g i| |f j-g j| := by
    rw [abs_le]
    constructor
    · linarith only [neg_abs_le (f i-g i),le_max_left |f i-g i| |f j-g j|,hi']
    linarith only [le_abs_self (f j-g j),le_max_right |f i-g i| |f j-g j|,hj']
  rw [he,hf]
  refine (mul_le_mul_of_nonneg_left hl hm).trans ?_
  rw [mul_max_of_nonneg _ _ hm]
  exact max_le (h i hi) (h j hj)

theorem clamp (hm : 0 ≤ m) (ha : m*|a-b| ≤ D)
    (hx : m*|x-y| ≤ D) (hu : m*|u-v| ≤ D) :
    m*|max a (min x u)-max b (min y v)| ≤ D := by
  refine (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_max _ _ _ _) hm).trans ?_
  rw [mul_max_of_nonneg _ _ hm]
  refine max_le ha ((mul_le_mul_of_nonneg_left (abs_min_sub_min_le_max _ _ _ _) hm).trans ?_)
  rw [mul_max_of_nonneg _ _ hm]
  exact max_le hx hu

theorem ramp (hm : 0 ≤ m) (hx : m*|x-y| ≤ D) (hu : m*|u-v| ≤ D) :
    m*|max (x-u) 0-max (y-v) 0| ≤ 2*D := by
  refine (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hm).trans ?_
  rw [show x-u-(y-v)=x-y-(u-v) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hm).trans ?_
  linarith only [hx,hu]

theorem cone (hm : 0 ≤ m) (hk : 1 ≤ K) (hd : 0 ≤ D)
    (ha : m*|a-b| ≤ K*D) (hx : m*|x-y| ≤ 2*(K*D)) :
    m*|a-K*x-(b-K*y)| ≤ 3*K^2*D ∧ m*|a+K*x-(b+K*y)| ≤ 3*K^2*D := by
  have hp := zero_le_one.trans hk
  have hi : m * (|a-b|+|K*(x-y)|) ≤ 3*K^2*D := by
    rw [abs_mul,abs_of_nonneg hp]
    linarith only [ha,mul_le_mul_of_nonneg_left hx hp,
      le_mul_of_one_le_left (mul_nonneg hp hd) hk]
  rw [show a-K*x-(b-K*y) = a-b-K*(x-y) by ring,
    show a+K*x-(b+K*y) = a-b+K*(x-y) by ring]
  exact ⟨(mul_le_mul_of_nonneg_left (abs_sub _ _) hm).trans hi,
    (mul_le_mul_of_nonneg_left (abs_add_le _ _) hm).trans hi⟩

end UniqueCFT.Rigidity.Newton.Envelope
end
