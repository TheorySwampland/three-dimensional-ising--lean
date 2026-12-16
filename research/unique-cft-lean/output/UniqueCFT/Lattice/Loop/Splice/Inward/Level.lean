module

public import UniqueCFT.Entropy.Splice.Inward.Origin
public import UniqueCFT.Lattice.Collar.Levels
public import UniqueCFT.Lattice.Loop.ContactPortion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The inward chart dilates about a point strictly between the rays.
For every signed portion of the cut the level displacement dominates
the extra error introduced by moving this center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Curve Geometry.Collar.Band

variable (p : Track) {k a ρ σ : ℝ}

theorem level_shift (hk : 1 < k) (z : ℂ) :
    |p.axisCut (lift p.r p.b k z) - k*p.axisCut z| ≤ 2*(k-1)*(p.b*p.r) := by
  have hk₀ : 0 < k := one_pos.trans hk
  have hw := mul_pos (sub_pos.mpr hk) p.length
  have hc : 0 ≤ p.u*(p.b*p.r) := (mul_pos p.u_pos p.length).le
  have ha : p.u*(p.b*p.r) ≤ 2*(p.b*p.r) :=
    mul_le_mul_of_nonneg_right (by linarith only [p.u_le,p.small]) p.length.le
  have he : p.across (lift p.r p.b k z) =
      k*p.across z - (k-1)*(p.u*(p.b*p.r)) := by
    rw [across_eq,across_eq,lift_re,lift_im,u]
    ring
  have hi : abs (|(lift p.r p.b k z).im| - k*|z.im|) ≤ (k-1)*(p.b*p.r) := by
    rw [show k*|z.im| = |k*z.im| by rw [abs_mul,abs_of_pos hk₀]]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [lift_im,add_sub_cancel_left,abs_mul,abs_of_neg (sub_neg.mpr hk),abs_of_pos p.length,
      neg_sub]
  rw [axisCut,axisCut,mul_min_of_nonneg _ _ hk₀.le,mul_min_of_nonneg _ _ hk₀.le,
    lift_re,he,abs_le]
  constructor
  · rw [le_sub_iff_add_le,add_min,add_min]
    exact min_le_min (min_le_min (by linarith only)
      (by linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hk.le)]))
        (by linarith only [(abs_le.mp hi).2])
  rw [sub_le_iff_le_add,add_min,add_min]
  exact min_le_min (min_le_min (by linarith only [hw])
    (by linarith only [hw,mul_nonneg (sub_nonneg.mpr hk.le) hc]))
      (by linarith only [hw,(abs_le.mp hi).1])

theorem strict_level (ha : 0 < a) (hρ : ρ ∈ levels a) (hσ : σ ∈ levels a)
    (hlt : ρ < σ) (hu : σ ≤ p.ρ) (hk : k = (p.r-ρ/256)/(p.r-σ/256))
    {i : Bool} {s : LineCut.Portion} {z : ℂ}
    (hx : s.broad (lowCut ρ) (highCut a ρ) (orient i (p.axisCut z)))
    (hp : 0 < orient i (p.axisCut (lift p.r p.b k z))) :
    s.strict (lowCut σ) (highCut a σ) (orient i (p.axisCut (lift p.r p.b k z))) := by
  have hd : 0 < p.r-σ/256 := by linarith only [p.rad,p.room,hu]
  have hg : 1 < k := by rw [hk,one_lt_div hd]; linarith only [hlt]
  have h₁ := sub_pos.mpr hg
  have h₂ : 0 < k := one_pos.trans hg
  have h₃ : (k-1)*(p.r-σ/256) = (σ-ρ)/256 := by
    rw [sub_mul,one_mul,(eq_div_iff hd.ne').mp hk]
    ring
  have hb : (k-1)*p.r ≤ (σ-ρ)/128 := by
    have hv : p.r ≤ 2*(p.r-σ/256) := by linarith only [p.room,hu,p.rad]
    linarith only [h₃,mul_le_mul_of_nonneg_left hv h₁.le]
  have hw : (k-1)*(p.b*p.r) ≤ (σ-ρ)/128 := (mul_le_mul_of_nonneg_left
    (by linarith only [p.width,p.rad] : p.b*p.r ≤ p.r) h₁.le).trans hb
  have hm : |orient i (p.axisCut (lift p.r p.b k z)) - k*orient i (p.axisCut z)| ≤
      2*(k-1)*(p.b*p.r) := by
    cases i
    · exact p.level_shift hg z
    change |-_ - k*(-_)| ≤ _
    rw [mul_neg,neg_sub_neg,abs_sub_comm]
    exact p.level_shift hg z
  apply hx.strict hp
  · intro hh
    have hv : lowCut ρ ≤ p.r := by unfold lowCut; linarith only [p.room,hlt,hu,ha,hρ.1]
    have ht := (mul_le_mul_of_nonneg_left hv h₁.le).trans hb
    have ht' : lowCut σ = lowCut ρ + (4/3)*(σ-ρ) := by unfold lowCut; ring
    linarith only [(abs_le.mp hm).2,hw,hlt,ht,ht',mul_le_mul_of_nonneg_left hh h₂.le]
  intro hh
  have hv : 0 ≤ highCut a ρ := by unfold highCut; linarith only [hσ.2,ha,hlt,hρ.1]
  have ht : highCut a σ = highCut a ρ - 2*(σ-ρ) := by unfold highCut; ring
  linarith only [(abs_le.mp hm).1,hw,hlt,ht,mul_le_mul_of_nonneg_left hh h₂.le,
    mul_nonneg h₁.le hv]

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
