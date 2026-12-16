module

public import UniqueCFT.Entropy.Inner.Rectangle.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Center the target middle strip at the origin. Each admissible wing
then fits inside the corresponding long panel, and the full common
part of those panels stays in the target middle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open MeasureTheory Set

theorem shrink {S : Finset Site → ℝ} (h : Submodular S) (ht : TranslationInvariant S)
    {s l a b : ℝ} (hs : 0 < s) (hl : l ∈ Icc (1000*s) (2*(1000*s)))
    (ha : a ∈ Icc 0 (4*(1000*s))) (hb : b ∈ Icc 0 (4*(1000*s))) :
    stripWing S (1000*s) l a b ≤ wingGap S (panel s false) (panel s true) := by
  obtain ⟨hl,hu⟩ := hl
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  have he : wingGap S (slab 0 (1000*s) (-l/2-a) (l/2))
      (slab 0 (1000*s) (-l/2) (l/2+b)) = stripWing S (1000*s) l a b := by
    rw [slab_gap ht (by linarith : -l/2-a ≤ -l/2)
      (by linarith : -l/2 < l/2) (by linarith : l/2 ≤ l/2+b),
      show l/2 - -l/2 = l by ring, show -l/2 - (-l/2-a) = a by ring,
      show l/2+b-l/2 = b by ring]
  rw [← he, slab_zero, slab_zero]
  have hA : Window (panel s false) := window_strip _ _ _
  have hB : Window (panel s true) := window_strip _ _ _
  apply wingGap_le h hA hB (window_strip _ _ _) (window_strip _ _ _)
  all_goals
    intro z hz
    simp only [panel, Bool.false_eq_true, ite_false, ite_true, mem_inter_iff, mem_union,
      mem_strip] at hz ⊢
    grind

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
