module

public import UniqueCFT.Entropy.Inner.Rectangle.Charge
public import UniqueCFT.Lattice.Pinned.Sweep
import Mathlib.Tactic.Linarith

/-! Reflecting either axis of a buffered rectangle preserves its
aspect-ratio estimate. The finite volume is chosen after the position,
length and orientation of each box have been fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open UniqueCFT.Entropy.Partition Filter

def start (i : Bool) (a b s : ℝ) := if i then a*s else -(b*s)

variable {s C d₀ a b c d : ℝ} {i j : Bool} {z : ℂ}

theorem inside_axis {x : ℝ} (h : a*s ≤ axis i x) (k : axis i x ≤ b*s) :
    start i a b s ≤ x ∧ x ≤ start i a b s + (b-a)*s := by
  cases i <;> simp only [start,axis,Bool.false_eq_true,↓reduceIte] at h k ⊢ <;>
    constructor <;> linarith only [h,k]

theorem expand_axis {x : ℝ} (h : start i a b s - s < x)
    (k : x < start i a b s + (b-a)*s + s) :
    (a-1)*s < axis i x ∧ axis i x < (b+1)*s := by
  cases i <;> simp only [start,axis,Bool.false_eq_true,↓reduceIte] at h k ⊢ <;>
    constructor <;> linarith only [h,k]

theorem InBox.inside (h : InBox s i j a b c d z) :
    InRectangle (start i a b s) (start j c d s) ((b-a)*s) ((d-c)*s) z := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  exact ⟨(inside_axis h₁ h₂).1,(inside_axis h₁ h₂).2,inside_axis h₃ h₄⟩

theorem AwayBox.outside (h : AwayBox s i j a b c d z) :
    Outside (start i a b s) (start j c d s) ((b-a)*s) ((d-c)*s) s z := by
  unfold Outside
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := expand_axis hn.1 hn.2.1
  obtain ⟨h₃,h₄⟩ := expand_axis hn.2.2.1 hn.2.2.2
  exact h h₁ h₂ h₃ h₄

theorem InBox.not_away (h : InBox s i j a b c d z) (hs : 0 < s) :
    ¬ AwayBox s i j a b c d z := by
  rintro ho
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  exact ho (by linarith) (by linarith) (by linarith) (by linarith)

theorem charge (h : PlaneRectangleDomination C d₀) (hC : 0 ≤ C)
    (hs : 0 < s) (hd : d₀ ≤ s) (ω : Circle × ℂ) (i j : Bool)
    (a b c d : ℝ) (hx : 0 < b-a) (hy : 0 < d-c)
    (hx' : b-a ≤ 10002) (hy' : d-c ≤ 10002) :
    ∀ᶠ n in atTop, Charge (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n))
      (position ω) s (C * 10003) i j a b c d := by
  have hl := mul_pos hx hs
  have ht := mul_pos hy hs
  filter_upwards [h ω (start i a b s) (start j c d s) _ _ _ hl.le ht.le
    (hl.trans_le (le_max_left _ _)) hs hd] with n hn
  intro P Q hp hq
  have hp' {k} (hk : k ∈ clip (planeBox n) (position ω) P) :=
    hp _ ((mem_clip _ _).mp hk).2
  have hq' {k} (hk : k ∈ clip (planeBox n) (position ω) Q) :=
    hq _ ((mem_clip _ _).mp hk).2
  have he : Disjoint (clip (planeBox n) (position ω) P) (clip (planeBox n) (position ω) Q) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (hp' h₁).not_away hs (hq' h₂)
  refine ⟨he,fun Z hZ => ?_⟩
  apply (hn.average hZ (Finset.sdiff_subset_sdiff (sub _ _ _) (Finset.Subset.refl Z))
    (Finset.sdiff_subset_sdiff (sub _ _ _) (Finset.Subset.refl Z))
    (he.mono Finset.sdiff_subset Finset.sdiff_subset)
    (fun _ hk => (hp' (Finset.mem_sdiff.mp hk).1).inside)
    (fun _ hk => (hq' (Finset.mem_sdiff.mp hk).1).outside)).trans
  apply mul_le_mul_of_nonneg_left _ hC
  have hm := max_le (mul_le_mul_of_nonneg_right hx' hs.le)
    (mul_le_mul_of_nonneg_right hy' hs.le)
  linarith only [(div_le_iff₀ hs).mpr hm]

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
