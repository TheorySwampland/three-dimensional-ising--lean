module

public import UniqueCFT.Entropy.Pulse.Variation.ZoomBox
public import UniqueCFT.Entropy.Pulse.Variation.Backdrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A rectangular reserve at the scale of the common chart. The
result is uniform over each one-sided family of approximations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p q r l' r' : Path}

theorem zoom_choose (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (hw' : Path.Straight (l'++p++r'))
    (j : Index s p q) (i : Bool) (a b t : ℝ)
    (hI : Icc a b ⊆ Ioo 0 (offset R h τ k p i)) :
    ∃ γ δ P : ℝ, 0 < γ ∧ 0 < δ ∧ δ ≤ γ/8192 ∧ 4 ≤ P ∧
    ∀ m : Index s p q, Inside j i a b t m →
      ∀ x₀ c w : ℝ, x₀ ∈ Icc a b → t ≤ c → c ≤ j.val i x₀ → 0 < w → w ≤ δ →
        (∀ x, |x-x₀| ≤ P*w → x ∈ Ioo 0 (offset R h τ k p i) ∧ m.val i x = c) →
        let z := 128*w/γ
        AffineRemote (128*w) (skyline s l p r m.val i x₀ c z) ∧
        AffineRemote (128*w) (skyline s l' p r' m.val i x₀ c z) ∧
        develop (Short.box (128*w)) ⊆ view p m.val R h τ k i x₀ c z := by
  obtain ⟨γ,hγ,hu⟩ := zoom_box he hw j i t hI
  obtain ⟨W,hW,hb⟩ := hu γ hγ le_rfl
  obtain ⟨P,hP,h₁⟩ := skyline_padding he hw j i a b t hγ
  obtain ⟨Q,_,h₂⟩ := skyline_padding he hw' j i a b t hγ
  let δ := min (γ/8192) (min W 1 / 128)
  refine ⟨γ,δ,128 * max P Q,hγ,by unfold δ; positivity,min_le_left _ _,?_,?_⟩
  · linarith only [hP,le_max_left P Q]
  intro m hm x₀ c w hx ht hc hw₀ hw₁ hf
  have hp : 0 < 128*w := by positivity
  have hs := (le_div_iff₀' (by norm_num : (0:ℝ)<128)).mp
    (hw₁.trans (min_le_right _ _))
  obtain ⟨hW',hw'⟩ := le_min_iff.mp hs
  have flat (B : ℝ) (hB : B ≤ max P Q) (x : ℝ) (hy : |x-x₀| ≤ B*(128*w)) :
      x ∈ Ioo 0 (offset R h τ k p i) ∧ m.val i x = c := by
    apply hf
    rw [mul_left_comm,← mul_assoc] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB
      (by norm_num : (0:ℝ) ≤ 128)) hw₀.le)
  have hA := h₁ m hm x₀ c _ hx ht hc hp hw' (flat P (le_max_left _ _))
  have hB := h₂ m hm x₀ c _ hx ht hc hp hw' (flat Q (le_max_right _ _))
  exact ⟨hA,hB,hb _ _ _ hp hW' hx ht hc m hm.fixed _
    (fun _ hy => backdrop_segment s l p r m.val i hy) hA⟩

end UniqueCFT.Entropy.Pulse.Variation
end
