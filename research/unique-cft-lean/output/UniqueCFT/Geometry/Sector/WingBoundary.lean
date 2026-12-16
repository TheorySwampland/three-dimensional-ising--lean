module

public import UniqueCFT.Geometry.Sector.WingMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
At finite speed the wing edge is the graph of a rational expression.
At limiting speed it is null, so its squared interval from an interior
point is the strict difference of two angular prices times a positive
factor. The negative tip uses the separate vertical height bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge RayCut Pulse Set

variable {R k y : ℝ} {F : Profile} {p : Point}

def rimPoint (R k : ℝ) (F : Profile) (y : ℝ) : Point :=
  let s := reach R F y
  (s-R-k*(s*(s*(1+y^2)-2*R))/(1+k*(s-R)),-(s*y),s-R)

theorem reach_pos (hR : 0 < R) (hF : Fits 1 1 0 F) (y : ℝ) : 0 < reach R F y :=
  div_pos (mul_pos two_pos hR) (one_pos.trans_le (hF.lower y))

theorem reach_mul (R : ℝ) (hF : Fits 1 1 0 F) (y : ℝ) : reach R F y * F y = 2*R :=
  div_mul_cancel₀ _ (one_pos.trans_le (hF.lower y)).ne'

theorem reach_le (hR : 0 < R) (hF : Fits 1 1 0 F) (y : ℝ) : |reach R F y - R| ≤ R := by
  have hp := reach_pos hR hF y
  have hu := (le_mul_of_one_le_right hp.le (hF.lower y)).trans_eq (reach_mul R hF y)
  exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hu]⟩

theorem rimPoint_sheet (hR : 0 < R) (hF : Fits 1 1 0 F) (k y : ℝ) :
    sheet R k (rimPoint R k F y) := by
  let s := reach R F y
  have hs : 0 < s := reach_pos hR hF y
  have hw : width R (s-R) ^ 2 = R^2 - (s-R)^2 := Real.sq_sqrt (sub_nonneg.mpr
    (sq_le_sq.mpr ((reach_le hR hF y).trans (le_abs_self R))))
  have h : (-(s*y))^2 - width R (s-R)^2 = s*(s*(1+y^2)-2*R) := by
    rw [hw]
    ring
  have he : 0 ≤ s*(s*(1+y^2)-2*R) := by
    have hu : F y ≤ 1+y^2 := by simpa [parabola] using hF.upper y
    exact mul_nonneg hs.le (sub_nonneg.mpr ((reach_mul R hF y).symm.trans_le
      (mul_le_mul_of_nonneg_left hu hs.le)))
  rcases lt_or_ge (width R (s-R)) |-(s*y)| with ht|ht
  · exact Or.inr ⟨ht,by simp only [rimPoint,← show s = reach R F y from rfl,h]⟩
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at h₀
  have hz := le_antisymm (h.symm.trans_le (sub_nonpos.mpr h₀)) he
  exact Or.inl ⟨by simp only [rimPoint,← show s = reach R F y from rfl,hz,mul_zero,zero_div,
    sub_zero],ht⟩

theorem rimPoint_graph (hR : 0 < R) (hF : Fits 1 1 0 F) {f : Slice}
    (hcl : ∀ q : Point, |q.2.2| ≤ R → 0 < R+q.2.2 →
      (R+q.2.2)*F (-q.2.1/(R+q.2.2)) ≤ 2*R → sheet R k q → q ∈ f.graph)
    (y : ℝ) : rimPoint R k F y ∈ f.graph := by
  apply hcl _ (reach_le hR hF y) _ _ (rimPoint_sheet hR hF k y)
  · simpa [rimPoint] using reach_pos hR hF y
  have hs := reach_pos hR hF y
  simp only [rimPoint, add_sub_cancel, neg_neg, mul_div_cancel_left₀ _ hs.ne']
  exact (reach_mul R hF y).le

theorem rimPoint_fixed (R k l : ℝ) (hF : Fits 1 1 0 F)
    (hy : F y = parabola 1 0 1 y) : rimPoint R k F y = rimPoint R l F y := by
  have he : reach R F y * (1+y^2) = 2*R := by
    have hw : 1+y^2 = F y := by simp [hy,parabola]
    rw [hw,reach_mul R hF]
  simp [rimPoint,he]

theorem turn_rimPoint (hR : 0 < R) (hF : Fits 1 1 0 F) (y : ℝ) :
    turn R (rimPoint R R⁻¹ F y) =
      (-reach R F y,reach R F y * y,reach R F y * y^2) := by
  have hp := reach_pos hR hF y
  have hd : 1+R⁻¹*(reach R F y - R) = reach R F y / R := by field_simp; ring
  simp only [turn, rimPoint, Prod.mk.injEq, hd]
  exact ⟨by ring, neg_neg _, by field_simp; ring⟩

theorem rimPoint_spacelike (hR : 0 < R) (hF : Fits 1 1 0 F)
    (hp : p ∈ cone ((2*R)⁻¹ • F)) (y : ℝ) :
    spacelike p (turn R (rimPoint R R⁻¹ F y)) := by
  have hd := cone_depth hp
  have hw := cone_height hp
  have he : (2*R)⁻¹ * F y = (reach R F y)⁻¹ := by
    rw [reach,inv_div,inv_mul_eq_div]
  have hh := cone_price_lt hp y
  rw [Pi.smul_apply,smul_eq_mul,he,price_eq hd hw,← one_div,div_lt_div_iff₀
    (reach_pos hR hF y) (determinant_pos hd hw)] at hh
  rw [turn_rimPoint hR hF]
  simp only [spacelike]
  unfold determinant quadratic depth at hh
  linarith only [hh]

theorem tip_spacelike (hp : p ∈ sector ((2*R)⁻¹ • F) (2*R)) :
    spacelike p (turn R (-R,0,-R)) := by
  have hd := cone_depth hp.1
  have he : height 0 p < 2*R := hp.2
  rw [height,sub_lt_comm,lt_div_iff₀ hd] at he
  simp only [turn,spacelike]
  unfold depth at he
  linarith only [he]

end UniqueCFT.Geometry.Sector.Wing
end
