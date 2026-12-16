module

public import UniqueCFT.Entropy.Splice.Support
import Mathlib.Tactic.Linarith

/-! Keeping a narrow annulus of the original disk makes the two
contacts local in their rigid frames. At a cut transverse to either
station a positive neighborhood fits the same straight arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Aperture

open Anchor Set Metric

variable {g : Bend} {r b L ρ δ : ℝ} {z : ℂ} {j : Bool}
    (h : Aperture g r b L ρ δ)
include h

private theorem inner_bound (hn : r-ρ < ‖z‖) (ht : |cross j z| ≤ 2*ρ)
    (hy : -2*ρ ≤ along j z) : r-3*ρ/2 < along j z := by
  by_contra! ha
  have hu := sq_le_sq' (a := along j z) (b := r-3*ρ/2)
    (by linarith only [hy,h.span,h.radius]) ha
  have he := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at he
  have hh := (sq_lt_sq₀ (show 0 ≤ r-ρ by linarith only [h.span,h.radius])
    (norm_nonneg _)).mpr hn
  linarith only [hu,he,hh,components j z,mul_le_mul_of_nonneg_right h.span h.radius.le,
    sq_nonneg ρ]

private theorem outer_bound
    (hc : cross j z ^ 2 + (along j z-r)^2 + 2*g.T*(along j z-r) < 0) :
    along j z < r ∧ (ρ ≤ |cross j z| → along j z < r-2*δ) := by
  constructor
  · by_contra! hs
    linarith only [hc,sq_nonneg (cross j z),sq_nonneg (along j z-r),
      mul_nonneg g.total.le (sub_nonneg.mpr hs)]
  intro ht
  by_contra! hs
  have he := pow_le_pow_left₀ h.radius.le ht 2
  rw [sq_abs] at he
  linarith only [hc,he,sq_nonneg (along j z-r),h.margin,
    mul_le_mul_of_nonneg_left hs g.total.le,mul_pos g.total h.positive]

theorem strip_at (hz : z ∈ support g r b L) (hn : r-ρ < ‖z‖)
    (hl : |line r z| ≤ 2*ρ) :
    ∃ j, cross j z = line r z ∧ |along j z - (r-ρ)| < ρ ∧
      (ρ ≤ |line r z| → |along j z - (r-ρ)| < ρ-2*δ) := by
  obtain ⟨j,he,hy,hc⟩ := h.local_cap hz hl
  have hi := h.inner_bound (j := j) hn (by rwa [he]) hy
  obtain ⟨hu,hb⟩ := h.outer_bound hc
  refine ⟨j,he,abs_lt.mpr ⟨by linarith only [hi,h.radius],by linarith only [hu]⟩,?_⟩
  intro ht
  have hh := hb (he.symm ▸ ht)
  exact abs_lt.mpr ⟨by linarith only [hi,h.thin,h.positive],by linarith only [hh]⟩

end UniqueCFT.Entropy.Sweep.Splice.Aperture
end
