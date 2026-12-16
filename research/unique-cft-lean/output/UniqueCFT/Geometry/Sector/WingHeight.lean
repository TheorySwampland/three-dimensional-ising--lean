module

public import UniqueCFT.Geometry.Sector.WingDevelop
public import UniqueCFT.Geometry.Pulse.ArmPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The outward swept sheet lies just below the future cone. The
negative height is bounded uniformly even near the null tip because
the transverse displacement is proportional to the depth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge Pulse RayCut Set

variable {R k M d : ℝ} {p : Point} {F : Profile}

def liftTurn (R d : ℝ) (p : Point) : Point := turn R p + (0,0,d)

theorem lift_depth (R d : ℝ) (p : Point) : depth 0 (liftTurn R d p) = R + p.2.2 := by
  simp [depth,liftTurn,turn,add_comm]

theorem lift_height (R d : ℝ) (p : Point) :
    height 0 (liftTurn R d p) = R-p.1+d-p.2.1^2/(R+p.2.2) := by
  rw [height,lift_depth]
  simp [liftTurn,turn]

theorem planar_height (hu : |p.2.2| < R) (hx : |p.2.1| ≤ width R p.2.2)
    (he : p.1 = p.2.2) (hd : 0 < d) : 0 < height 0 (liftTurn R d p) := by
  have hs : 0 < R+p.2.2 := by linarith only [(abs_lt.mp hu).1]
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hx'
  rw [lift_height,he,sub_pos,div_lt_iff₀ hs]
  linarith only [hx',Arm.width_circle hu.le,mul_pos hd hs]

theorem swept_height (hu : |p.2.2| < R) (hv : 0 < 1+k*p.2.2)
    (he : p.1 = p.2.2 - k * (p.2.1^2 - (width R p.2.2)^2) / (1+k*p.2.2)) (d : ℝ) :
    height 0 (liftTurn R d p) =
      d - (1-k*R) * ((p.2.1^2 - (width R p.2.2)^2) / ((R+p.2.2)*(1+k*p.2.2))) := by
  have hs : 0 < R+p.2.2 := by linarith only [(abs_lt.mp hu).1]
  rw [lift_height,he,show (width R p.2.2)^2 = R^2 - p.2.2^2 from
    eq_sub_of_add_eq (Arm.width_circle hu.le)]
  apply mul_left_cancel₀ (mul_pos hs hv).ne'
  let D := p.2.1^2 - (R^2 - p.2.2^2)
  linear_combination
    (R+p.2.2) * div_mul_cancel₀ (k*D) hv.ne' -
    (1+k*p.2.2) * div_mul_cancel₀ (p.2.1^2) hs.ne' +
    (1-k*R) * div_mul_cancel₀ D (mul_pos hs hv).ne'

theorem swept_bounds (hR : 0 < R) (hk : k*R < 1) (hv : 1 ≤ 2*R*k)
    (hu : |p.2.2| < R) (hx : width R p.2.2 < |p.2.1|)
    (he : p.1 = p.2.2 - k * (p.2.1^2 - (width R p.2.2)^2) / (1+k*p.2.2))
    (hy : |-p.2.1/(R+p.2.2)| < M) :
    let d := (1-k*R)*(1+2*R*M^2)
    0 < height 0 (liftTurn R d p) ∧ height 0 (liftTurn R d p) ≤ d := by
  have hs : 0 < R+p.2.2 := by linarith only [(abs_lt.mp hu).1]
  have hq : R+p.2.2 < 2*R*(1+k*p.2.2) := by
    linarith only [mul_le_mul_of_nonneg_right hv hs.le,mul_pos hR (sub_pos.mpr hk)]
  have ha : 0 < 1+k*p.2.2 := pos_of_mul_pos_right (hs.trans hq) (by positivity)
  have hb := mul_pos hs ha
  have hδ : 0 ≤ p.2.1^2 - (width R p.2.2)^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ width R p.2.2 from Real.sqrt_nonneg _) hx.le 2
    rw [sq_abs] at h
    exact sub_nonneg.mpr h
  have hh : p.2.1^2 ≤ M^2 * (R+p.2.2)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hy.le 2
    rw [sq_abs,div_pow,neg_sq,div_le_iff₀ (by positivity)] at h
    exact h
  have ht : (p.2.1^2 - (width R p.2.2)^2) / ((R+p.2.2)*(1+k*p.2.2)) ≤ 2*R*M^2 := by
    rw [div_le_iff₀ hb]
    linarith only [hh,sq_nonneg (width R p.2.2),
      mul_le_mul_of_nonneg_right hq.le (mul_nonneg (sq_nonneg M) hs.le)]
  dsimp only
  rw [swept_height hu ha he]
  exact ⟨sub_pos.mpr (mul_lt_mul_of_pos_left (ht.trans_lt (lt_one_add _)) (sub_pos.mpr hk)),
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr hk.le) (div_nonneg hδ hb.le))⟩

theorem exists_angle_bound (R : ℝ) (ht : Trimmed 1 1 0 F) :
    ∃ M : ℝ, ∀ p ∈ domain R F, width R p.2.2 < |p.2.1| → |-p.2.1/(R+p.2.2)| < M := by
  obtain ⟨_,M,_,hM⟩ := ht
  refine ⟨M,fun p hp hx => ?_⟩
  by_contra! hn
  have he := hM _ (Or.inr (by simpa only [sub_zero] using hn))
  apply hx.not_ge
  apply le_of_lt
  apply (domain_roof hp.1).mp
  exact ⟨hp.1,by rw [unitRoof,← he]; exact hp.2⟩

end UniqueCFT.Geometry.Sector.Wing
end
