module

public import UniqueCFT.Geometry.Pulse.RailSlice
public import UniqueCFT.Geometry.Pulse.SliceUnion
public import UniqueCFT.Geometry.Pulse.RailCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single strict graph contains both rails and the two horizontal
tails. At a tail of height u the separation is bounded below by the
convex combination, with weights 1 − u/a and u/a, of the squared
distance to the endpoint and the product of height and rail gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Rails

open Wedge Set

variable {a L : ℝ} {s : Rails a L}

private theorem interpolation {δ u K m v d B : ℝ} (ha : 0 < a) (hu : 0 < u) (hu' : u < a)
    (hk : 0 ≤ K) (hm : m ≤ K * d^2) (hn : m ≤ K * (a*δ))
    (hd : δ ≤ a - v + d^2 / a) (hb : d^2 + u * (a-u) ≤ B) :
    m ≤ K * (u * (u-v) + B) := by
  have he := mul_le_mul_of_nonneg_left hd ha.le
  rw [mul_add,mul_div_cancel₀ _ ha.ne'] at he
  have hg : (a-u) * d^2 + u * (a*δ) ≤ a * (u*(u-v) + B) := by
    linarith only [mul_le_mul_of_nonneg_left he hu.le,mul_le_mul_of_nonneg_left hb ha.le]
  exact le_of_mul_le_mul_left (by
    linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hu'.le),
      mul_le_mul_of_nonneg_left hn hu.le,mul_le_mul_of_nonneg_left hg hk]) ha

private theorem tail_estimate {v : ℝ → ℝ} {δ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (ho : ∀ x, x ∉ Ioo 0 L → v x = 0)
    (hg : ∀ x e, e ∉ Ioo 0 L → δ ≤ a - v x + (x-e)^2 / a)
    (hl : ∃ C : ℝ, ∀ x y, |v x - v y| ≤ C * |x-y|) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ tailWindow a L, ∀ x : ℝ, ∀ u : ℝ, 0 < u → u < a →
      u * (a-u) = z.im * (a-z.im) →
      (v x / 2)^2 ≤ K * (u * (u-v x) + (z.re-x)^2) := by
  obtain ⟨C,hC⟩ := hl
  let K := 1 + max (C^2) (C^2 * L^2 / (a*δ))
  have hc : C^2 < K := lt_add_of_pos_of_le one_pos (le_max_left _ _)
  have hk := (sq_nonneg _).trans_lt hc
  have hm (x e : ℝ) (he : e ∉ Ioo 0 L) : (v x / 2)^2 ≤ C^2 * (x-e)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hC x e) 2
    rw [ho e he,sub_zero,sq_abs,mul_pow,sq_abs] at hh
    linarith only [hh,sq_nonneg (v x)]
  refine ⟨K,hk,fun z hz x u hu hu' he => ?_⟩
  by_cases hx : x ∈ Ioo 0 L
  · obtain ⟨e,hout,he'⟩ := cap_margin hz hx
    refine interpolation ha hu hu' hk.le
      ((hm x e hout).trans (mul_le_mul_of_nonneg_right hc.le (sq_nonneg _))) ?_
      (hg x e hout) (by rw [he]; exact he')
    have ht : C^2 * L^2 / (a*δ) < K :=
      lt_add_of_pos_of_le one_pos (le_max_right _ _)
    have hv := hm x 0 (by simp)
    rw [sub_zero] at hv
    exact hv.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1.le hx.2.le 2) (sq_nonneg _)).trans
      ((div_lt_iff₀ (mul_pos ha hd)).mp ht).le)
  rw [ho x hx,zero_div,zero_pow (by decide : 2 ≠ 0),sub_zero]
  exact mul_nonneg hk.le (add_nonneg (mul_self_nonneg _) (sq_nonneg _))

theorem Guarded.bound_tails (hs : s.Guarded) :
    Slice.Bound s.seams (plane '' tailWindow a L) := by
  obtain ⟨δ,hd,hg⟩ := s.gap
  apply Slice.Bound.union_left
  · obtain ⟨K,hk,he⟩ := tail_estimate s.pos hd s.g_out
      (fun x e h => by simpa only [s.k_out e h] using hg x e) hs.upper
    refine ⟨K,hk,?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [Slice.square_comm,time_plane,sub_zero]
    simpa only [Slice.square,time,plane,sub_zero] using
      he z hz x z.im hz.1 hz.2.1 rfl
  · obtain ⟨C,hC⟩ := hs.lower
    obtain ⟨K,hk,he⟩ := tail_estimate (v := fun x => a-s.k x) (L := L) s.pos hd
      (fun x hx => sub_eq_zero.mpr (s.k_out x hx).symm)
      (fun x e h => by
        simpa only [sub_sub_cancel,s.g_out e h,sub_zero,sub_sq_comm e x] using hg e x)
      ⟨C,fun x y => by simpa only [sub_sub_sub_cancel_left,abs_sub_comm (s.k y)] using hC x y⟩
    refine ⟨K,hk,?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨z,hz,rfl⟩
    have hv := he z hz x (a-z.im) (sub_pos.mpr hz.2.1) (sub_lt_self _ hz.1)
      (by rw [sub_sub_cancel,mul_comm])
    rw [time_plane,sub_zero]
    simp only [Slice.square,time,plane]
    linarith only [hv]

theorem Guarded.exists_slice_with_tails (hs : s.Guarded) :
    ∃ f : Slice, s.seams ⊆ f.graph ∧ plane '' tailWindow a L ⊆ f.graph := by
  obtain ⟨f,hf⟩ := hs.exists_slice
  obtain ⟨g,hg⟩ := ((f.bound.mono hf hf).union (Slice.bound_plane _) hs.bound_tails).slice
  exact ⟨g,union_subset_iff.mp hg⟩

end UniqueCFT.Geometry.Pulse.Rails
end
