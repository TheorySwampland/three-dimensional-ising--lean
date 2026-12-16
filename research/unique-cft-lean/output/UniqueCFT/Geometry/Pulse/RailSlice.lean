module

public import UniqueCFT.Geometry.Pulse.Slice
public import UniqueCFT.Geometry.Pulse.RailGuard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common slice through the two seams

Along each seam the Minkowski separation is exactly the square of
the horizontal displacement. Across the seams it is bounded below by
the product of their null distance and the positive separation margin.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Rails

open Wedge Set

variable {a L : ℝ} {s : Rails a L}

def seams (s : Rails a L) : Set Point :=
  range (fun x => (0, x, s.g x)) ∪ range (fun y => (a, y, s.k y))

private theorem same_side {f : ℝ → ℝ} {C K : ℝ} (hc : C^2 ≤ K)
    (h : ∀ x y, |f x - f y| ≤ C * |x - y|) (u x y : ℝ) :
    (time (u,x,f x) - time (u,y,f y)) ^ 2 ≤ K *
      ((u-u) * (f x-f y) + (x-y) ^ 2) := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) (h x y) 2
  rw [sq_abs, mul_pow, sq_abs] at ht
  simp only [time, sub_self, zero_mul, zero_add]
  linarith only [ht, mul_le_mul_of_nonneg_right hc (sq_nonneg (x-y)), sq_nonneg (f x-f y)]

private theorem cross_side (s : Rails a L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y,
      (time (0,x,s.g x) - time (a,y,s.k y)) ^ 2 ≤ K *
        ((0-a) * (s.g x-s.k y) + (x-y) ^ 2) := by
  obtain ⟨u,hu⟩ := s.bounded_g
  obtain ⟨v,hv⟩ := s.bounded_k
  obtain ⟨δ,hδ,hd⟩ := s.gap
  have ha := s.pos
  let M := (u + v + a) / 2
  have ht := mul_pos ha hδ
  refine ⟨M^2 / (a*δ), div_nonneg (sq_nonneg _) ht.le, fun x y => ?_⟩
  have h₁ : |time (0,x,s.g x) - time (a,y,s.k y)| ≤ M := by
    simp only [time, M]
    exact abs_le.mpr (by
      constructor <;> linarith only [ha, (abs_le.mp (hu x)).1, (abs_le.mp (hu x)).2,
        (abs_le.mp (hv y)).1, (abs_le.mp (hv y)).2])
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (hd x y) ha.le
  rw [mul_add, mul_div_cancel₀ _ ha.ne'] at h₃
  refine h₂.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₃]) (sq_nonneg _)

theorem Guarded.exists_slice (hs : s.Guarded) :
    ∃ f : Slice, s.seams ⊆ f.graph := by
  obtain ⟨u,hu⟩ := hs.upper
  obtain ⟨v,hv⟩ := hs.lower
  obtain ⟨K,hk,he⟩ := s.cross_side
  let B := max K (max (u^2) (v^2))
  have hb : K ≤ B := le_max_left _ _
  have hw (x y) : (time (0,x,s.g x) - time (a,y,s.k y)) ^ 2 ≤ B *
      ((0-a) * (s.g x-s.k y) + (x-y) ^ 2) := by
    have hd : 0 ≤ (0-a) * (s.g x-s.k y) + (x-y) ^ 2 := by
      obtain ⟨δ,hδ,hd⟩ := s.gap
      have h := mul_le_mul_of_nonneg_left (hd x y) s.pos.le
      rw [mul_add, mul_div_cancel₀ _ s.pos.ne'] at h
      linarith only [h, mul_pos s.pos hδ]
    exact (he x y).trans (mul_le_mul_of_nonneg_right hb hd)
  refine Slice.minkowski (hk.trans hb) ?_
  rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩) _ (⟨y,rfl⟩ | ⟨y,rfl⟩)
  · exact same_side ((le_max_left (u^2) (v^2)).trans (le_max_right K _)) hu 0 x y
  · exact hw x y
  · dsimp only
    rw [sub_sq_comm, sub_sq_comm x y,
      show (a-0) * (s.k x-s.g y) = (0-a) * (s.g y-s.k x) by ring]
    exact hw y x
  · exact same_side ((le_max_right (u^2) (v^2)).trans (le_max_right K _)) hv a x y

end UniqueCFT.Geometry.Pulse.Rails
end
