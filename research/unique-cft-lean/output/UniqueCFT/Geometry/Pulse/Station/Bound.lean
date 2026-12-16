module

public import UniqueCFT.Geometry.Pulse.SliceUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict bounds on two moving pieces. On a compact interval a
deformation away from every point of the fixed piece preserves the
strict bound as soon as it increases Minkowski separation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Set

variable {A B : Set Point} {p q : Point} {F G : ℝ → Point} {a b L z : ℝ}

theorem Bound.positive (h : Bound A B) (hp : p ∈ A) (hq : q ∈ B) (hne : p ≠ q) :
    0 < square p q := by
  obtain ⟨K,hK,h⟩ := h
  by_contra! hs
  have ht := (h p hp q hq).trans (mul_nonpos_of_nonneg_of_nonpos hK.le hs)
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp (ht.antisymm (sq_nonneg _)))
  have hd : position p = position q := by
    rw [square_eq,he,sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero] at hs
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (hs.antisymm (sq_nonneg _)))
  have hr := congrArg Complex.re hd
  have hi := congrArg Complex.im hd
  simp only [time,position] at he hr hi
  exact hne (Prod.ext (by linarith only [hi,he]) (Prod.ext hr (by linarith only [hi,he])))

theorem bound_of_compact (ha : IsCompact A) (hb : IsCompact B)
    (h : ∀ p ∈ A, ∀ q ∈ B, 0 < square p q) : Bound A B := by
  let f (x : Point × Point) := (time x.1 - time x.2)^2
  let g (x : Point × Point) := square x.1 x.2
  have hf : Continuous f := by unfold f time; fun_prop
  have hg : Continuous g := by unfold g square; fun_prop
  have hu : ContinuousOn (fun x => f x / g x) (A ×ˢ B) :=
    hf.continuousOn.div hg.continuousOn (fun _ hx => (h _ hx.1 _ hx.2).ne')
  obtain ⟨C,hC⟩ := (ha.prod hb).exists_bound_of_continuousOn hu
  refine ⟨max 1 C,one_pos.trans_le (le_max_left _ _),fun p hp q hq => ?_⟩
  rw [← div_le_iff₀ (h p hp q hq)]
  exact (le_abs_self _).trans ((hC (p,q) ⟨hp,hq⟩).trans (le_max_right _ _))

theorem Bound.adjust (h : Bound A (range F)) (ha : IsCompact A) (hg : Continuous G)
    (hc : ∀ x, G x ≠ F x → x ∈ Icc a b)
    (hne : ∀ p ∈ A, ∀ x ∈ Icc a b, p ≠ F x)
    (hs : ∀ p ∈ A, ∀ x ∈ Icc a b, square p (F x) ≤ square p (G x)) :
    Bound A (range G) := by
  have hh : Bound A (G '' Icc a b) := by
    apply bound_of_compact ha (isCompact_Icc.image hg)
    rintro p hp _ ⟨x,hx,rfl⟩
    exact (h.positive hp (mem_range_self _) (hne p hp x hx)).trans_le (hs p hp x hx)
  refine (h.union_right hh).mono Subset.rfl ?_
  rintro _ ⟨x,rfl⟩
  by_cases he : G x = F x
  · exact Or.inl ⟨x,he.symm⟩
  exact Or.inr ⟨x,hc x he,rfl⟩

private theorem flat_mono (p : Point) {x y z : ℝ} (h : |p.2.1-y| ≤ |p.2.1-x|) :
    square p (z,y,z) ≤ square p (z,x,z) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at hh
  exact add_le_add le_rfl hh

/-- A horizontal continuation needs tests in a bounded interval
only. The interval may be taken as large as the fixed piece requires. -/
theorem bound_of_flat (ha : IsCompact A)
    (hf : ∀ x, x ∉ Ioo 0 L → F x = (z,x,z))
    (h : ∀ M : ℝ, 0 < M → L < M → Bound A (F '' Icc (-M) M)) :
    Bound A (range F) := by
  obtain ⟨C,hC⟩ := ha.exists_bound_of_continuousOn
    (show Continuous (fun p : Point => p.2.1) from continuous_fst.comp continuous_snd).continuousOn
  let M := max (max 0 L) C + 1
  have hm : 0 < M := (le_max_left 0 L).trans_lt
    ((le_max_left _ C).trans_lt (lt_add_one _))
  have hl : L < M := (le_max_right 0 L).trans_lt
    ((le_max_left _ C).trans_lt (lt_add_one _))
  obtain ⟨K,hk,he⟩ := h M hm hl
  refine ⟨K,hk,?_⟩
  rintro p hp _ ⟨x,rfl⟩
  have hp' : |p.2.1| ≤ M :=
    (hC p hp).trans ((le_max_right _ _).trans (lt_add_one _).le)
  rcases lt_or_ge x (-M) with hx|hx
  · have hh := he p hp _ (mem_image_of_mem F (left_mem_Icc.mpr (neg_le_self hm.le)))
    rw [hf _ (fun e => (neg_nonpos.mpr hm.le).not_gt e.1)] at hh
    rw [hf _ (fun e => (hx.le.trans (neg_nonpos.mpr hm.le)).not_gt e.1)]
    refine hh.trans (mul_le_mul_of_nonneg_left (flat_mono p ?_) hk.le)
    rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hp').1),
      abs_of_nonneg (sub_nonneg.mpr (hx.le.trans (abs_le.mp hp').1))]
    exact sub_le_sub_left hx.le _
  rcases le_or_gt x M with ht|ht
  · exact he p hp _ (mem_image_of_mem F (show x ∈ Icc (-M) M from ⟨hx,ht⟩))
  have hh := he p hp _ (mem_image_of_mem F (right_mem_Icc.mpr (neg_le_self hm.le)))
  rw [hf _ (fun e => hl.not_gt e.2)] at hh
  rw [hf _ (fun e => (hl.trans ht).not_gt e.2)]
  refine hh.trans (mul_le_mul_of_nonneg_left (flat_mono p ?_) hk.le)
  rw [abs_of_nonpos (sub_nonpos.mpr (abs_le.mp hp').2),
    abs_of_nonpos (sub_nonpos.mpr ((abs_le.mp hp').2.trans ht.le))]
  exact neg_le_neg (sub_le_sub_left ht.le _)

end UniqueCFT.Geometry.Pulse.Slice
end
