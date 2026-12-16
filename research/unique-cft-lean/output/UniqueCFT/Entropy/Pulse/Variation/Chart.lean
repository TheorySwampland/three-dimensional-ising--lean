module

public import UniqueCFT.Entropy.Pulse.Variation.ViewCut
public import UniqueCFT.Entropy.Pulse.Variation.Screen
public import UniqueCFT.Entropy.Pulse.Variation.ZoomInside
import Mathlib.Tactic.Positivity

/-! One flat change has the same centered frame in any two placements.
Its cost is compared with the same rectangle before and after motion.
The boost may be arbitrarily large or small, but the maximum allowed
height and the lateral padding are fixed before choosing the change. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord Set

variable {R h τ k z w : ℝ} {s : Speed R h τ k} {l p q r l' r' : Path}

theorem chart (he : Path.endpoint p = Path.endpoint q) (hw : Path.Straight (l++p++r))
    {m n : Index s p q} {i : Bool} {x c : ℝ}
    (hz : 0 < z) (hle : m ≤ n) (hfix : m.val (!i) = n.val (!i))
    (hg : AffineRemote (128*w) (skyline s l p r m.val i x c z))
    (hs : Small w (rise m.val n.val i x z)) (hi : Inner w (rise m.val n.val i x z))
    (hb : develop (Short.box (128*w)) ⊆ view p m.val R h τ k i x c z) :
    Chart he hw m n i x c w z := by
  refine ⟨hz,lens_moving he hw m i x c hz,?_,hg,hs,hi,view_open m i x c hz,
    view_open n i x c hz,screen_open he hw m i x c hz,hb,view_inside he hw m i x c hz,
    view_changed he hw hle hfix x c hz,
    subset_inter (screen_inside he hw m i x c hz) (screen_outside he hw m i x c hz hs.pos hb)⟩
  rw [lens_moving he hw n i x c hz,skyline_add s l p r m.val n.val]

theorem charts (he : Path.endpoint p = Path.endpoint q) (hw : Path.Straight (l++p++r))
    (hw' : Path.Straight (l'++p++r')) (j : Index s p q) (i : Bool)
    (a b t : ℝ) (_hab : a ≤ b) (hI : Icc a b ⊆ Ioo 0 (offset R h τ k p i)) :
    ∃ δ P : ℝ, 0 < δ ∧ 4 ≤ P ∧ ∀ β : ℝ, 0 < β → β ≤ δ → ∀ m n : Index s p q,
      Inside j i a b t m → Inside j i a b t n →
      Layer.Single (offset R h τ k p i) β (m.val i) (n.val i) →
      ∀ x₀ c w : ℝ, x₀ ∈ Icc a b → t ≤ c → c ≤ j.val i x₀ → 0 < w → w ≤ δ →
      (∀ x, |x-x₀| ≤ P*w → x ∈ Ioo 0 (offset R h τ k p i) ∧ m.val i x = c) →
      (∀ x, n.val i x ≠ m.val i x → |x-x₀| ≤ w/64) →
      ∃ z : ℝ, Chart he hw m n i x₀ c w z ∧ Chart he hw' m n i x₀ c w z := by
  obtain ⟨γ,δ,P,hγ,hδ,hδ',hP,h⟩ := zoom_choose he hw hw' j i a b t hI
  refine ⟨δ,P,hδ,hP,?_⟩
  intro β _ hβ m n hm hn hb x₀ c w hx ht hc hw₀ hw₁ hf hu
  obtain ⟨h₁,h₂,h₃⟩ := h m hm x₀ c w hx ht hc hw₀ hw₁ hf
  obtain ⟨hs,hi⟩ := rise_small hγ (hβ.trans hδ') hw₀ hb hu
  have hz : 0 < 128*w/γ := by positivity
  have hfix := hm.fixed.trans hn.fixed.symm
  have hle : m ≤ n := by
    intro u
    by_cases hui : u = i
    · subst u
      exact hb.mono
    have hu : u = !i := by cases u <;> cases i <;> first | rfl | exact (hui rfl).elim
    exact hu ▸ hfix.le
  exact ⟨_,chart he hw hz hle hfix h₁ hs hi h₃,chart he hw' hz hle hfix h₂ hs hi h₃⟩

end UniqueCFT.Entropy.Pulse.Variation
end
