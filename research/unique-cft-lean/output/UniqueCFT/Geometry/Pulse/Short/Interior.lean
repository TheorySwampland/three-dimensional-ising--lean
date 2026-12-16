module

public import UniqueCFT.Geometry.Pulse.Short.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local clearance on an arbitrary guarded rail

For an interior point there is no need for a uniform width or
a nonzero shear. Narrowing the platform relative to the Lipschitz
constant and the distances to both ends supplies the two estimates
in the stationary frame.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Set

variable {a L x : ℝ} {i : Rails a L}

theorem small_room_of_guarded (h : i.Guarded) (hx : x ∈ Ioo 0 L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ s : ℝ, ρ ≤ s ∧ s ≤ δ ∧ Room i 128 ρ s x ∧ FrameBound i 128 ρ s x 0 := by
  obtain ⟨C,hC⟩ := h.upper
  obtain ⟨b,hb,hg⟩ := i.gap
  let s := min δ b
  have hs : 0 < s := lt_min hδ hb
  let ρ := min (min x (L-x)) (min (min a s) (s/(|C|+1)))
  have hp : 0 < ρ := lt_min (lt_min hx.1 (sub_pos.mpr hx.2))
    (lt_min (lt_min i.pos hs) (by positivity))
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅⟩ := show
      (ρ ≤ x ∧ ρ ≤ L-x) ∧ (ρ ≤ a ∧ ρ ≤ s) ∧ ρ ≤ s/(|C|+1) by
    simpa only [le_min_iff] using (show ρ ≤ min (min x (L-x))
      (min (min a s) (s/(|C|+1))) from le_rfl)
  have hr : x ≤ L-ρ := by linarith only [h₂]
  have hgap (y : ℝ) (_ : |y-x| ≤ ρ/128) (u : ℝ) :
      s/128 ≤ i.k u - i.g y + (y-u)^2/a := by
    exact le_trans (by linarith only [hs,show s ≤ b from min_le_right _ _]) (hg y u)
  have ht (y : ℝ) :
      |i.g y - i.g x| ≤ 4*s*(|y-x|/ρ + ((y-x)/ρ)^2) := by
    have hl : C ≤ 4*s/ρ := by
      rw [le_div_iff₀ hp]
      have hb := (le_div_iff₀ (by positivity : 0 < |C|+1)).mp h₅
      linarith only [hb,mul_le_mul_of_nonneg_left (le_abs_self C) hp.le,hp,hs]
    apply (hC y x).trans
    apply (mul_le_mul_of_nonneg_right hl (abs_nonneg (y-x))).trans
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have hf : FrameBound i 128 ρ s x 0 := by
    refine frame_of_tangent hp h₄ h₁ hr ?_ ?_
    · intro y
      simpa only [mul_zero,zero_mul,sub_zero] using ht y
    · intro y hy
      simpa only [i.g_out y hy,zero_sub,abs_neg] using ht y
  refine ⟨ρ,s,h₄,min_le_left _ _,⟨by norm_num,hp,hs,?_,⟨0,hf⟩,hgap,
    cap_of_gap hp h₁ hr hgap⟩,hf⟩
  rw [sq]
  exact mul_le_mul h₃ h₄ hp.le i.pos.le

theorem room_of_guarded (h : i.Guarded) (hx : x ∈ Ioo 0 L) :
    ∃ ρ s : ℝ, Room i 128 ρ s x := by
  obtain ⟨ρ,s,_,_,r,_⟩ := small_room_of_guarded h hx one_pos
  exact ⟨ρ,s,r⟩

end UniqueCFT.Geometry.Pulse.Short
end
