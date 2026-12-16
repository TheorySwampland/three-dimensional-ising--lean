module

public import UniqueCFT.Geometry.Sector.TiltForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Change the distinguished direction of an inverse-radius profile.
A null rotation and a spatial half-turn induce the projective coordinate
r = -1/(y-m). Profile comparison extends across the omitted direction
on each side by continuity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Set Filter
open scoped Topology

structure FrameChange (m : ℝ) (F G : Profile) : Prop where
  source : Continuous F
  target : Continuous G
  eq : ∀ r : ℝ, r ≠ 0 → G r = r^2 * F (m - 1/r)

def halfTurn (p : Point) : Point := (-p.2.2,-p.2.1,-p.1)

theorem halfTurn_twice (p : Point) : halfTurn (halfTurn p) = p := by
  simp [halfTurn]

def frame (m : ℝ) : Point ≃ₜ Point where
  toFun p := halfTurn (weylMove 0 (-m) p)
  invFun p := weylMove (-0) (- -m) (halfTurn p)
  left_inv p := by
    dsimp only
    rw [halfTurn_twice]
    simpa only [neg_neg] using weylMove_inv (-0) (- -m) p
  right_inv p := by dsimp only; rw [weylMove_inv, halfTurn_twice]
  continuous_toFun := by unfold halfTurn weylMove nullMove; fun_prop
  continuous_invFun := by unfold halfTurn weylMove nullMove; fun_prop

theorem frame_apply (m : ℝ) (p : Point) :
    frame m p = halfTurn (weylMove 0 (-m) p) := rfl

theorem frame_determinant (m : ℝ) (p : Point) :
    determinant (frame m p) = determinant p := by
  simp only [frame_apply, halfTurn, determinant, weylMove, nullMove, depth]
  ring

private theorem positive_iff {p : Point} :
    0 < depth 0 p ∧ 0 < height 0 p ↔ 0 < depth 0 p ∧ 0 < determinant p := by
  refine and_congr_right fun hd => ?_
  rw [height, sub_pos, div_lt_iff₀ hd, mul_comm, determinant, sub_pos]

theorem frame_positive (m : ℝ) (p : Point) :
    0 < depth 0 (frame m p) ∧ 0 < height 0 (frame m p) ↔
    0 < depth 0 p ∧ 0 < height 0 p := by
  rw [positive_iff, positive_iff, frame_determinant]
  constructor
  · rintro ⟨hd, h⟩
    have hi : 0 < determinant (frame m p) := by rwa [frame_determinant]
    have hv : 0 < (frame m p).2.2 :=
      pos_of_mul_pos_right ((sq_nonneg _).trans_lt (sub_pos.mp hi)) hd.le
    exact ⟨by simpa only [frame_apply, halfTurn, weylMove, nullMove, depth, zero_sub] using hv,h⟩
  · rintro ⟨hd, h⟩
    have hv : 0 < (frame m p).2.2 := by
      simpa only [frame_apply, halfTurn, weylMove, nullMove, depth, zero_sub] using hd
    have hi : 0 < determinant (frame m p) := by rwa [frame_determinant]
    exact ⟨pos_of_mul_pos_left ((sq_nonneg _).trans_lt (sub_pos.mp hi)) hv.le,h⟩

theorem frame_price (m : ℝ) {p : Point} (hd : 0 < depth 0 p) (hh : 0 < height 0 p)
    {r : ℝ} (hr : r ≠ 0) :
    price (frame m p) r = r^2 * price p (m - 1/r) := by
  obtain ⟨hd', hh'⟩ := (frame_positive m p).mpr ⟨hd,hh⟩
  rw [price_eq hd' hh', price_eq hd hh, frame_determinant, ← mul_div_assoc]
  congr 1
  simp only [quadratic, frame_apply, halfTurn, weylMove, nullMove, depth]
  field_simp
  ring

private theorem price_continuous (p : Point) : Continuous (price p) := by
  unfold price
  fun_prop

private theorem le_of_punctured {F G : Profile} (hf : Continuous F) (hg : Continuous G)
    (m : ℝ) (h : ∀ r, r ≠ m → F r ≤ G r) : F ≤ G := by
  intro r
  by_cases hr : r = m
  · subst r
    exact le_of_tendsto_of_tendsto
      ((hf.tendsto m).mono_left (nhdsWithin_le_nhds (s := Ioi m)))
      ((hg.tendsto m).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hi => h _ (ne_of_gt hi))
  exact h r hr

variable {m : ℝ} {F G : Profile} {p : Point}

theorem FrameChange.le_price (h : FrameChange m F G) (hd : 0 < depth 0 p)
    (hh : 0 < height 0 p) :
    G ≤ price (frame m p) ↔ F ≤ price p := by
  constructor
  · intro hg
    apply le_of_punctured h.source (price_continuous p) m
    intro y hy
    have hr : 1/(m-y) ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr hy.symm)
    have he := hg (1/(m-y))
    rw [h.eq _ hr, frame_price _ hd hh hr, one_div_one_div, sub_sub_cancel] at he
    exact le_of_mul_le_mul_left he (sq_pos_of_ne_zero hr)
  · intro hf
    apply le_of_punctured h.target (price_continuous _) 0
    intro r hr
    rw [h.eq _ hr, frame_price _ hd hh hr]
    exact mul_le_mul_of_nonneg_left (hf _) (sq_nonneg _)

theorem FrameChange.preimage (h : FrameChange m F G) :
    frame m ⁻¹' cone G = cone F := by
  rw [cone, cone, Homeomorph.preimage_interior]
  apply congrArg interior
  ext p
  simp only [mem_preimage, mem_ofPred_eq, ← and_assoc, frame_positive]
  exact and_congr_right fun hp => h.le_price hp.1 hp.2

theorem FrameChange.image (h : FrameChange m F G) :
    frame m '' cone F = cone G := by
  rw [← h.preimage, image_preimage_eq _ (frame m).surjective]

end UniqueCFT.Geometry.Sector
end
