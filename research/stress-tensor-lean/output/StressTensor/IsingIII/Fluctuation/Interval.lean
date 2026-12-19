module

public import StressTensor.IsingIII.Fluctuation.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Interval concentration and second moments for finite conditional blocks.
Clipping the identity leaves a margin of one around the target interval.
The estimate is uniform in the translation and in the configurations outside
the blocks. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

namespace Blocks

private def clip (b L x : ℝ) : ℝ := max (-(1 + L)) (min (1 + L) (x - b))

private theorem clip_mono (b L : ℝ) : Monotone (clip b L) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (by linarith))

private theorem clip_sq (b : ℝ) {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    clip b L x ^ 2 ≤ (1 + L) ^ 2 := by
  rw [sq_le_sq, abs_of_nonneg (by linarith : 0 ≤ 1 + L)]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_gap {b L x y d : ℝ} (hd : d ≤ 1)
    (hx : |x - b| ≤ L) (hy : d ≤ |x - y|) :
    d ≤ |clip b L x - clip b L y| := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have he : clip b L x = x - b := by
    unfold clip
    rw [min_eq_right (by linarith : x - b ≤ 1 + L), max_eq_right (by linarith)]
  rw [he]
  rcases le_abs.mp hy with h | h
  · apply le_trans _ (le_abs_self _)
    have hh : clip b L y ≤ x - b - d :=
      max_le (by linarith) (min_le_of_right_le (by linarith))
    linarith
  · apply le_trans _ (neg_le_abs _)
    have hh : d + (x - b) ≤ clip b L y :=
      le_max_of_le_right (le_min (by linarith) (by linarith))
    linarith

variable {Ω I K : Type} [Fintype Ω] [Fintype I] [Fintype K]
variable {w X : Ω → ℝ} {T : I → K → Ω → Ω} {R d : ℝ}
variable (h : Blocks w X T R d)
include h

/-- The identity test gives the extensive lower bound directly. -/
theorem second (hn : 0 < Fintype.card I) (hd : 0 ≤ d) :
    Fintype.card I * d ^ 2 ≤
      (Fintype.card K * (1 + R)) ^ 2 * avg w (fun x => X x ^ 2) := by
  simpa only [id_eq, avg_const h.mass] using h.estimate hn id monotone_id
    (fun _ => d) (fun _ => hd) (fun _ _ hy => hy)

/-- A soft or sharp interval indicator has mean of order
`(1 + L) / sqrt (card I)`. Only the size of the local gap enters.
There is no bound on the absolute size of the sum or its individual terms. -/
theorem interval (hn : 0 < Fintype.card I) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (b L : ℝ) (hL : 0 ≤ L) (g : Ω → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hg' : ∀ x, g x ≤ 1) (hs : ∀ x, L < |X x - b| → g x = 0) :
    Fintype.card I * d ^ 2 * avg w g ^ 2 ≤
      (Fintype.card K * (1 + R)) ^ 2 * (1 + L) ^ 2 := by
  have hc (x : Ω) (y : ℝ) (hy : d ≤ |X x - y|) :
      d * g x ≤ |clip b L (X x) - clip b L y| := by
    rcases le_or_gt |X x - b| L with hx | hx
    · exact (mul_le_of_le_one_right hd (hg' x)).trans (clip_gap hd' hx hy)
    rw [hs x hx, mul_zero]
    exact abs_nonneg _
  have ha : avg w (fun x => d * g x) = d * avg w g := by
    simp only [avg, Finset.mul_sum, mul_left_comm d]
  have hb : avg w (fun x => clip b L (X x) ^ 2) ≤ (1 + L) ^ 2 :=
    (avg_mono h.pos (fun x => clip_sq b hL (X x))).trans_eq (avg_const h.mass _)
  have hh := h.estimate hn (clip b L) (clip_mono b L) (fun x => d * g x)
    (fun x => mul_nonneg hd (hg x)) hc
  rw [ha, mul_pow, ← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))

end Blocks

end StressTensor.IsingIII.Fluctuation
end
