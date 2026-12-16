module

public import UniqueCFT.Entropy.Pulse.Variation.Backdrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The rise is common to both placements. A fixed bound on the
original height suffices at every width after the change of frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {p q : Path}

theorem skyline_add (s : Speed R h τ k) (l p r : Path) (f g : Shape)
    (i : Bool) (x c t : ℝ) :
    skyline s l p r g i x c t = skyline s l p r f i x c t + rise f g i x t := by
  funext y
  simp only [skyline,rise,focus,Pi.add_apply,Pi.sub_apply,sub_zero]
  rw [← backdrop_sub s l p r g f i (y+x)]
  ring

theorem rise_small {γ β w : ℝ} {m n : Index s p q} {i : Bool} {x₀ : ℝ}
    (hγ : 0 < γ) (hβ : β ≤ γ/8192) (hw : 0 < w)
    (hs : Layer.Single (offset R h τ k p i) β (m.val i) (n.val i))
    (hn : ∀ x, n.val i x ≠ m.val i x → |x-x₀| ≤ w/64) :
    Small w (rise m.val n.val i x₀ (128*w/γ)) ∧
      Inner w (rise m.val n.val i x₀ (128*w/γ)) := by
  have hl (z : Index s p q) : Layer.Lip (z.val i) := z.property.elim (·.lip i) (·.lip i)
  have hd : Layer.Lip (n.val i-m.val i) := (hl n).sub (hl m)
  have hp : 0 < 128*w/γ := by positivity
  have h₁ : Small w (rise m.val n.val i x₀ (128*w/γ)) := by
    refine ⟨hw,continuous_const.mul ((hd.continuous.comp
      (continuous_id.add continuous_const)).sub continuous_const),?_,?_,?_⟩
    · intro y
      exact mul_nonneg hp.le (sub_nonneg.mpr (sub_nonneg.mpr (hs.mono (y+x₀))))
    · intro y
      simp only [rise,focus,Pi.sub_apply,sub_zero]
      have h : n.val i (y+x₀)-m.val i (y+x₀) ≤ γ/8192 :=
        (sub_le_iff_le_add'.mpr (hs.height _)).trans hβ
      refine (mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_
      field_simp
      ring
    intro y hy
    have h : n.val i (y+x₀) ≠ m.val i (y+x₀) := by
      intro he
      exact hy (by simp [rise,focus,he])
    simpa only [add_sub_cancel_right] using hn _ h
  exact ⟨h₁,⟨h₁.continuous,h₁.compact,focus_slope hd x₀ 0 _⟩,hw,h₁.nonneg,
    fun x => (h₁.height x).trans (by linarith only [hw]),
    fun x hx => (h₁.support x hx).trans (by linarith only [hw])⟩

end UniqueCFT.Entropy.Pulse.Variation
end
