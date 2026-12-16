module

public import UniqueCFT.Entropy.Loop.Anchor.Junction
public import UniqueCFT.Entropy.Loop.Anchor.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The moving front is the inner circle on one side of the join
and the exterior of the second circle on the other. Their signed
clock is strictly ordered in the active window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set MeasureTheory Metric Real

variable (g : Bend) {r : ℝ} {z : ℂ}

def interval := Ioo (g.T/8) (7*g.T/8)

theorem positive (hr : r ∈ g.interval) : 0 < r :=
  (by linarith only [g.total] : 0 < g.T/8).trans hr.1

theorem opposite (hr : r ∈ g.interval) : g.T-r ∈ g.interval :=
  ⟨by linarith only [hr.2],by linarith only [hr.1]⟩

theorem small (hr : r ∈ g.interval) : 24*g.d < r :=
  lt_of_le_of_lt (by linarith only [g.narrow,g.flat]) hr.1

def front (r : ℝ) : Set ℂ :=
  {z | (g.pivot z ≤ r ∧ dist z (pole r) < r) ∨
    (r < g.pivot z ∧ g.T-r ≤ dist (g.rev z) (pole (g.T-r)))}

theorem measurable_pivot : Measurable g.pivot := by unfold pivot; fun_prop

theorem measurable_front (r : ℝ) : MeasurableSet (g.front r) :=
  ((measurableSet_le g.measurable_pivot measurable_const).inter
    (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)).union
  ((measurableSet_lt measurable_const g.measurable_pivot).inter
    (measurableSet_le measurable_const (g.measurable_rev.dist measurable_const)))

theorem front_left (hp : g.pivot z ≤ r) :
    z ∈ g.front r ↔ dist z (pole r) < r :=
  ⟨fun h => (h.resolve_right fun a => hp.not_gt a.1).2,fun h => Or.inl ⟨hp,h⟩⟩

theorem front_right (hp : r < g.pivot z) :
    z ∈ g.front r ↔ g.T-r ≤ dist (g.rev z) (pole (g.T-r)) :=
  ⟨fun h => (h.resolve_left fun a => hp.not_ge a.1).2,fun h => Or.inr ⟨hp,h⟩⟩

theorem front_rev (hp : g.pivot z ≠ r) :
    z ∈ g.front r ↔ g.rev z ∉ g.front (g.T-r) := by
  rcases hp.lt_or_gt with h|h
  · rw [g.front_left h.le,g.front_right (by rw [pivot_rev]; linarith only [h]),
      Layout.rev_rev,sub_sub_cancel,not_le]
  rw [g.front_right h,g.front_left (by rw [pivot_rev]; linarith only [h]),not_lt]

theorem front_early (hr : r ∈ g.interval) (hz : z ∈ g.core) (ht : g.clock z < r) :
    z ∈ g.front r := by
  rcases le_or_gt (g.pivot z) r with h|h
  · rw [g.front_left h,← radiusAt_lt hz.2.2 (g.positive hr)]
    exact (g.left hz h).1.mp ht
  rw [g.front_right h,← not_lt,← radiusAt_lt (g.rev_core hz).2.2
    (g.positive (g.opposite hr)),← (g.right hz h.le).1]
  exact ht.not_gt

theorem front_late (hr : r ∈ g.interval) (hz : z ∈ g.core) (ht : r < g.clock z) :
    z ∉ g.front r := by
  rcases le_or_gt (g.pivot z) r with h|h
  · rw [g.front_left h,← radiusAt_lt hz.2.2 (g.positive hr),← (g.left hz h).1]
    exact ht.not_gt
  rw [g.front_right h,not_le,← radiusAt_lt (g.rev_core hz).2.2 (g.positive (g.opposite hr))]
  exact (g.right hz h.le).1.mp ht

private theorem below_disk (hr : r ∈ g.interval) (hx : 0 < z.re) (hy : -2*g.d < z.im)
    (hu : z.im ≤ -g.Y) (hp : g.pivot z ≤ r) : dist z (pole r) < r := by
  have h₀ := g.positive hr
  have h₁ := g.small hr
  have hh : z.re ≤ r * sin g.α := by
    unfold pivot at hp
    have he := (div_le_iff₀ g.sine).mp (sub_le_iff_le_add.mp hp)
    apply le_of_mul_le_mul_right _ g.cosine
    have hh := mul_le_mul_of_nonneg_right
      (show r+z.im ≤ r*cos g.α by
        have ht := mul_le_mul_of_nonneg_right (show r ≤ g.T by linarith only [hr.2,g.total])
          (sub_nonneg.mpr (cos_le_one g.α))
        linarith only [hu,ht,g.rise]) g.sine.le
    exact (he.trans hh).trans_eq (by ring)
  have hi : r*sin g.α^2 ≤ 7*g.Y/4 := by
    have h₂ : sin g.α^2 ≤ 2*(1-cos g.α) := by
      linarith only [sin_sq_add_cos_sq g.α,sq_nonneg (1-cos g.α)]
    have h₃ := mul_le_mul_of_nonneg_right hr.2.le (sq_nonneg (sin g.α))
    linarith only [h₃,mul_le_mul_of_nonneg_left h₂ g.total.le,g.rise]
  have hv : z.im^2+2*r*z.im ≤ g.Y^2-2*r*g.Y := by
    have hm := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ z.im-g.Y+2*r by
      linarith only [hy,g.short,h₁,g.radius])
    linarith only [hm]
  rw [← sq_lt_sq₀ dist_nonneg h₀.le]
  have he := pow_le_pow_left₀ hx.le hh 2
  rw [mul_pow] at he
  linarith only [he,mul_le_mul_of_nonneg_left hi h₀.le,hv,pole_dist z r,
    mul_pos (show 0 < r/4-g.Y by linarith only [h₁,g.short,g.radius]) g.high]

theorem plate_front (hr : r ∈ g.interval) : g.plate ⊆ g.front r := by
  intro z hz
  have hv := g.small hr
  rcases hz.2 with hl|hh|hm
  · have hp : g.pivot z ≤ r := by
      have h₁ := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hl.1 g.cosine.le) g.sine.le
      rw [pivot]
      linarith only [h₁,hv,g.radius,hz.1.2.2.1]
    exact Or.inl ⟨hp,pole_mono (by linarith only [g.total]) hl.2 hr.1.le⟩
  · have hp : r < g.pivot z := by
      have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh.1 g.cosine.le) g.sine.le
      rw [g.span,mul_right_comm,mul_div_cancel_right₀ _ g.sine.ne'] at ht
      rw [pivot]
      linarith only [ht,hz.1.2.2.2,hr.2,g.rise,g.short,g.flat,g.narrow,g.radius]
    exact Or.inr ⟨hp,le_of_not_gt fun he =>
      hh.2.not_gt (pole_mono (g.positive (g.opposite hr)) he (g.opposite hr).2.le)⟩
  rcases le_or_gt z.im (-g.Y) with h|h
  · rcases le_or_gt (g.pivot z) r with hp|hp
    · exact Or.inl ⟨hp,g.below_disk hr hm.1.1 hz.1.2.2.1 h hp⟩
    exact Or.inr ⟨hp,le_of_not_gt fun he =>
      (sub_nonneg.mpr h).not_gt (pole_below he).2.2⟩
  exact g.front_early hr ⟨hm.1,h,hz.1.2.2.2⟩ ((hm.2.resolve_left h.not_ge).trans hr.1)

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
