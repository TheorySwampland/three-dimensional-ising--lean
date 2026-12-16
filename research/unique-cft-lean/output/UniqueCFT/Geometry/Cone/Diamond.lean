module

public import UniqueCFT.Geometry.Cone.Axis
public import UniqueCFT.Geometry.Cone.Rectangle
import UniqueCFT.Analysis.Abel.Inversion

/-! Rigidity of the two-ended cap averages on long intervals. The formula
for the axial diamond holds pointwise. The leading coefficient of the
quadratic deficit is forced by integrability in the finite Abel inversion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

variable {a p : ℝ} {q : ℝ → ℝ} {L : ℝ → ℝ → ℝ}

/-- The two long-interval cap identities determine both the entire
quadratic and the diamond reading at each allowed interval. -/
theorem TwoEnds.diamond (h : TwoEnds a p q L) :
    ∃ b c : ℝ, (∀ T, q T = p * T ^ 2 + b * T + c) ∧
      ∀ T t : ℝ, a < t → L T t = -2 * q T / t - (2 * p * T + b) := by
  obtain ⟨A, b, c, hq⟩ := h.quadratic
  have inv (T : ℝ) : p - A = 0 ∧
      ∀ t > a, L T t = -(2 * A * T + b) + 2 * (-q T) / t := by
    apply Abel.invert h.base (h.monotone T)
    intro t ht
    have hp := h.base.trans_lt ht
    refine ⟨(h.forward T t ht).1, (h.forward T t ht).2.trans ?_⟩
    rw [hq, hq]
    field_simp
    ring
  have hA : p = A := sub_eq_zero.mp (inv 0).1
  subst A
  refine ⟨b, c, hq, ?_⟩
  intro T t ht
  rw [(inv T).2 t ht]
  ring

/-- One complete implication from positive heights and cap exhaustion
on both ends, with no short-interval hypotheses. -/
theorem AxisHeights.diamond (h : AxisHeights a p q L) :
    ∃ b c : ℝ, (∀ T, q T = p * T ^ 2 + b * T + c) ∧
      ∀ T t : ℝ, a < t → L T t = -2 * q T / t - (2 * p * T + b) := by
  obtain ⟨b, c, hq, hl⟩ := h.twoEnds.diamond
  exact ⟨b, c, hq, fun T t ht => by
    simpa only [longReading, ite_eq_left ht] using hl T t ht⟩

/-- In center and radius coordinates the diamond reading has exactly
one linear and one inverse-radius term. -/
theorem AxisHeights.centered (h : AxisHeights a p q L) (S R : ℝ) (hr : a < 2 * R) :
    L (S - R) (2 * R) = p * R - q S / R := by
  obtain ⟨b, c, hq, hl⟩ := h.diamond
  have hp : 0 < R := by linarith [h.base]
  rw [hl _ _ hr, hq, hq]
  field_simp
  ring

/-- The unbounded-cone intercept is exactly recovered from two nested
finite intervals with the original lower endpoint. -/
theorem AxisHeights.intercept (h : AxisHeights a p q L) :
    ∃ b : ℝ, ∀ T t : ℝ, a < t →
      2 * L T (2 * t) - L T t = -(2 * p * T + b) := by
  obtain ⟨b, _, _, hl⟩ := h.diamond
  refine ⟨b, fun T t ht => ?_⟩
  rw [hl _ _ (by linarith [h.base] : a < 2 * t), hl _ _ ht]
  ring

/-- The same intercept at zero is a difference of two interior diamonds
of equal radius, as needed on the common domain. -/
theorem AxisHeights.interior_difference (h : AxisHeights a p q L)
    (R t : ℝ) (hr : a < 2 * R) (ht : a < t) :
    L (R / 2 - R) (2 * R) - L (-R / 2 - R) (2 * R) =
      2 * L 0 (2 * t) - L 0 t := by
  obtain ⟨b, c, hq, hl⟩ := h.diamond
  have hp : 0 < R := by linarith [h.base]
  rw [h.centered _ R hr, h.centered _ R hr, hq, hq,
    hl _ _ (by linarith [h.base] : a < 2 * t), hl _ _ ht]
  field_simp
  ring

end UniqueCFT.Geometry.Cone
end
