module

public import UniqueCFT.Entropy.Pulse.Variation.InsideChannel
public import UniqueCFT.Entropy.Pulse.Variation.Lens
import Mathlib.Tactic.Linarith

/-! The unchanged exterior stays outside the common rectangular
opening. The middle region and the unchanged arms are transported by
the same lens, including when it reverses time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p q r : Path}
    (he : Path.endpoint p = Path.endpoint q) (hw : Path.Straight (l++p++r))
    (m : Index s p q) (i : Bool) (x c : ℝ) {t w : ℝ}

theorem screen_open (ht : 0 < t) : IsOpen (screen he hw m i x c t) := by
  have ho : IsOpen (movingRegion (pair he hw m).val (!i)) := by
    cases i
    · exact (pair he hw m).val.open_upper
    · exact (pair he hw m).val.open_lower
  exact open_lens R h τ k l i x c ht
    ((ho.union (open_tails _ _)).union (open_arms _ _ _ _ _ _ _))

theorem screen_separate (ht : 0 < t) :
    ∀ u ∈ screen he hw m i x c t, ∀ z ∈ view p m.val R h τ k i x c t,
      spacelike u z := by
  obtain ⟨hm,_,ha,hb⟩ := inside_channel he hw m
  rintro _ ⟨u,hu,rfl⟩ _ ⟨z,hz,rfl⟩
  rw [← lens_place R h τ k l i x c t,lens_spacelike ht]
  have hy := mem_image_of_mem (railFrame R) (mem_image_of_mem (transport h τ k l) hz)
  rcases hu with (hu|hu)|hu
  · cases i
    · exact Rails.upper_channel hu (hm hy)
    · exact Rails.lower_channel hu (hm hy)
  · exact space_symm (hb _ hy _ hu)
  · exact space_symm (ha _ hy _ hu)

theorem screen_outside (ht : 0 < t) (hw' : 0 < w)
    (hi : develop (Short.box (128*w)) ⊆ view p m.val R h τ k i x c t) :
    screen he hw m i x c t ⊆ Short.outside (64*w) := by
  have hbox : Short.box (64*w) ⊆ Short.box (128*w) := by
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1,hw'],by linarith only [hz.1.2,hw']⟩,
      hz.2.1,by linarith only [hz.2.2,hw']⟩
  rw [Short.outside,develop_exterior]
  exact interior_maximal (fun u hu z hz =>
    screen_separate he hw m i x c ht u hu z (hi (develop_mono hbox hz)))
    (screen_open he hw m i x c ht)

end UniqueCFT.Entropy.Pulse.Variation
end
