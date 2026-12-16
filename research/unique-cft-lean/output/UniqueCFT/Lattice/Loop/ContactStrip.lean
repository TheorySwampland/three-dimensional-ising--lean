module

public import UniqueCFT.Lattice.Loop.ContactNormal
import Mathlib.Tactic.Linarith

/-!
On one common strip in the physical plane, each conditioning region
is a circular annulus or the part of that annulus on the positive ray.
The width is independent of the two radii in the label range.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real Set Metric UniqueCFT.Geometry

variable {d r m : ℝ} {z : ℂ} {E : Set ℂ} {both : Bool} {j : ℕ}

structure Track (d r m : ℝ) (both : Bool) (E : Set ℂ) : Prop where
  band : ∀ z ∈ E, ‖z‖ ∈ Ioo (d-r) (d+r)
  forward : region d r (m-angleWidth) (m+angleWidth) ⊆ E
  reverse : both = true → region d r (m-π-angleWidth) (m-π+angleWidth) ⊆ E
  one : both = false → E ⊆ region d r (m-5*angleWidth) (m+5*angleWidth)

theorem Gap.step_track (h : Gap d r) (hj : j ∈ Finset.Ico 4 12) :
    Track d r (stepAngle j) false (stepFirst d r j ∩ stepSecond d r j) := by
  have hp := angleWidth_pos
  obtain ⟨hl,hu⟩ := step_range hj
  have he : (j+1:ℝ)*angleWidth-0 ≤ π+π/2 := by
    unfold angleWidth at *
    linarith only [hu]
  unfold stepFirst stepSecond stepAngle
  rw [h.inter hp.le (by linarith) (by linarith) he]
  exact ⟨fun _ hz => h.annular hz,mono (by linarith) (by linarith),
    fun hf => Bool.false_ne_true hf |>.elim,fun _ => mono (by linarith) (by linarith)⟩

theorem Gap.gap_track (h : Gap d r) :
    Track d r gapAngle true (long₁ d r ∩ long₂ d r) := by
  have hp := angleWidth_pos
  refine ⟨fun _ hz => h.annular hz.1,?_,?_,fun hf => (Bool.false_ne_true hf.symm).elim⟩
  · unfold long₁ long₂ gapAngle
    exact subset_inter (mono (by linarith) (by linarith)) (mono (by linarith) (by linarith))
  intro _
  rw [h.overlap,← path₀ h.large,← path₂ h.large]
  apply Subset.trans _ subset_union_left
  apply mono
  · unfold gapAngle angleWidth
    linarith only [pi_pos]
  unfold gapAngle angleWidth
  linarith only [pi_pos]

def lineWidth := sin angleWidth / 32

theorem lineWidth_pos : 0 < lineWidth := div_pos width_sin_pos (by norm_num)

theorem lineWidth_le : lineWidth ≤ 1/32 := div_le_div_of_nonneg_right (sin_le_one _) (by norm_num)

theorem ContactRange.inner (h : ContactRange d r) : 1/8 ≤ d-r := by
  linarith only [h.margin,h.lower]

theorem ContactRange.cone (h : ContactRange d r) (hz : ‖z‖ ∈ Ioo (d-r) (d+r))
    (hs : |side m z| < lineWidth) :
    |side m z| < sin angleWidth * |projection z m| := by
  have hu := hs.trans_le lineWidth_le
  have hv := h.inner.trans_lt hz.1
  have hp : (1:ℝ)/32 < |projection z m| := by
    have h₁ := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr hu
    have h₂ := (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mpr hv
    apply (sq_lt_sq₀ (by norm_num) (abs_nonneg _)).mp
    rw [sq_abs]
    rw [sq_abs] at h₁
    linarith only [side_square z m,h₁,h₂]
  apply hs.trans
  rw [lineWidth,div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left hp width_sin_pos

theorem Track.on_strip (g : Track d r m both E) (h : ContactRange d r)
    (hs : |side m z| < lineWidth) :
    z ∈ E ↔ ‖z‖ ∈ Ioo (d-r) (d+r) ∧ (both = true ∨ 0 < projection z m) := by
  constructor
  · intro hz
    have hn := g.band z hz
    refine ⟨hn,?_⟩
    cases both
    · right
      by_contra! hh
      have hx := h.cone hn hs
      rw [abs_of_nonpos hh] at hx
      exact h.opposite_miss hx (g.one rfl hz)
    exact Or.inl rfl
  rintro ⟨hn,hb⟩
  have hx := h.cone hn hs
  rcases lt_or_ge 0 (projection z m) with hp|hp
  · rw [abs_of_pos hp] at hx
    exact g.forward (h.axis_mem hx hn)
  apply g.reverse (hb.resolve_right hp.not_gt)
  apply h.axis_mem _ hn
  have he : side (m-π) z = -side m z := by
    rw [side_eq,side_eq,cos_sub_pi,sin_sub_pi]
    ring
  have hv : projection z (m-π) = -projection z m := by
    rw [projection,projection,cos_sub_pi,sin_sub_pi]
    ring
  rw [he,abs_neg,hv]
  rwa [abs_of_nonpos hp] at hx

end UniqueCFT.Entropy.Sweep.ArcLoop
end
