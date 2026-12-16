module

public import UniqueCFT.Geometry.RayCut.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two uniform envelope errors tend to zero in the unmodified
corner. Every fixed larger tube therefore contains the whole translated
domain for all sufficiently large indices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Filter Set Wedge
open scoped Topology

/-- The lower and upper profiles used here may be infinite extensions
of a finite swept region. -/
structure Enclosure (a : ℝ) (A : ℕ → Set Point) where
  d : ℕ → ℝ
  e : ℕ → ℝ
  vanish_d : Tendsto d atTop (𝓝 0)
  vanish_e : Tendsto e atTop (𝓝 0)
  bounds : ∀ᶠ n in atTop, 0 < d n ∧ 0 ≤ e n ∧
    ∃ g k : ℝ → ℝ, A n ⊆ channel a g k ∧
      (∀ y, y ^ 2 / (a + d n) - e n ≤ g y) ∧
      ∀ y, k y ≤ a + y ^ 2 / d n + e n

namespace Enclosure

variable {a : ℝ} {A : ℕ → Set Point} (E : Enclosure a A)

def offset (n : ℕ) := correction (E.d n) (E.e n)

theorem offset_tendsto : Tendsto E.offset atTop (𝓝 0) := by
  have h := E.vanish_d.neg.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)) |>.prodMk_nhds
    (E.vanish_e.const_mul 2))
  simpa only [neg_zero, mul_zero] using! h

theorem upper {t : ℝ} (ht : a < t) :
    ∀ᶠ n in atTop, (fun p => p + E.offset n) '' A n ⊆ tube a t t := by
  have h := (E.vanish_d.const_add a).add (E.vanish_e.const_mul 4)
  rw [mul_zero, add_zero, add_zero] at h
  filter_upwards [E.bounds, h.eventually_le_const ht] with n hn hl
  obtain ⟨hd, he, _, _, ha, hg, hk⟩ := hn
  exact (image_mono ha).trans ((channel_subset hd he hg hk).trans (tube_mono hl hl))

end Enclosure
end UniqueCFT.Geometry.RayCut
end
