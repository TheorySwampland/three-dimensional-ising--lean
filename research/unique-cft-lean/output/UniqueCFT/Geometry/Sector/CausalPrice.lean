module

public import UniqueCFT.Geometry.Sector.TiltForm
public import UniqueCFT.Geometry.Pulse.Develop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Along a future causal displacement all angular prices decrease.
This follows by testing the quadratic forms in the extremizing
direction of the final point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Filter Set
open scoped Topology

variable {c a b : ℝ} {p q : Point} {F : Profile}

open Pulse

theorem light_of_causal (h : time q ≤ time p) (hs : ¬ spacelike p q) (c s : ℝ) :
    light c s q ≤ light c s p := by
  have h₁ : 0 ≤ (depth 0 p-depth 0 q)+(p.2.2-q.2.2) := by
    unfold time at h
    unfold depth
    linarith only [h]
  have h₂ : (p.2.1-q.2.1)^2 ≤ (depth 0 p-depth 0 q)*(p.2.2-q.2.2) := by
    unfold spacelike at hs
    unfold depth
    linarith only [not_lt.mp hs]
  have h₃ : 0 ≤ (depth 0 p-depth 0 q)*(p.2.2-q.2.2) := (sq_nonneg _).trans h₂
  have ha : 0 ≤ depth 0 p-depth 0 q := by
    by_contra! hn
    exact (mul_neg_of_neg_of_pos hn (by linarith only [h₁,hn])).not_ge h₃
  have hb : 0 ≤ p.2.2-q.2.2 := by
    by_contra! hn
    exact (mul_neg_of_pos_of_neg (by linarith only [h₁,hn]) hn).not_ge h₃
  have hsv : (2*c*s*(p.2.1-q.2.1))^2 ≤
      (c^2*(depth 0 p-depth 0 q)+s^2*(p.2.2-q.2.2))^2 := by
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (2*c*s)),
      sq_nonneg (c^2*(depth 0 p-depth 0 q)-s^2*(p.2.2-q.2.2))]
  have hh := le_of_sq_le_sq hsv (by positivity)
  unfold light
  linarith only [hh]

theorem price_of_light (hd : 0 < depth 0 p) (hh : 0 < height 0 p)
    (hd' : 0 < depth 0 q) (hh' : 0 < height 0 q)
    (h : ∀ c s, light c s q ≤ light c s p) : price p ≤ price q := by
  intro y
  let c := p.2.2 - p.2.1*y
  let s := p.2.1 - depth 0 p*y
  have hm : c-s*y = quadratic p 1 y := by unfold c s quadratic; ring
  have he : light c s p = determinant p * quadratic p 1 y := by
    unfold c s light determinant quadratic
    ring
  have ha := (light_bound hd' hh' c s y).trans (mul_le_mul_of_nonneg_right
    (h c s) (price_pos hd' hh' y).le)
  rw [hm,he] at ha
  have hp : 0 < quadratic p 1 y := by
    have hv := price_pos hd hh y
    rw [price_eq hd hh] at hv
    exact (div_pos_iff_of_pos_right (determinant_pos hd hh)).mp hv
  rw [price_eq hd hh,div_le_iff₀ (determinant_pos hd hh)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [ha]

theorem future_iff (p : Point) :
    0 < depth 0 p ∧ 0 < height 0 p ↔ ‖position p‖ < time p := by
  have he : determinant p = time p ^ 2 - ‖position p‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    unfold time position determinant depth
    dsimp only
    ring
  constructor
  · rintro ⟨hd,hh⟩
    have hp := determinant_pos hd hh
    have hv := (div_nonneg (sq_nonneg _) hd.le).trans_lt (sub_pos.mp hh)
    have ht : 0 < time p := by unfold time; unfold depth at hd; linarith
    exact (sq_lt_sq₀ (norm_nonneg _) ht.le).mp (by linarith only [hp,he])
  · intro hp
    have ha : |(p.1+p.2.2)/2| < time p := (Complex.abs_im_le_norm _).trans_lt hp
    have hd : 0 < depth 0 p := by
      unfold depth
      unfold time at ha
      linarith only [(abs_lt.mp ha).2]
    refine ⟨hd,sub_pos.mpr ((div_lt_iff₀ hd).mpr ?_)⟩
    have hv := (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hp.le)).mpr hp
    unfold determinant at he
    linarith only [he,hv]

end UniqueCFT.Geometry.Sector
end
