module

public import UniqueCFT.Entropy.Pulse.Shoulder
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Every transverse slice of a subluminal path has a global, strictly
increasing horizontal coordinate. The constant-bend extensions outside
the path avoid any choice of inverse at either endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse PulseWord Set

/-- Uniform geometric assumptions on all the words of one table. -/
structure Speed (R h τ k : ℝ) : Prop where
  radius : 0 < R
  step : 0 < h
  shoulder : 0 < τ
  short : τ < 1/4
  subluminal : R * |k| < 1

namespace Speed

variable {R h τ k u x y : ℝ} (s : Speed R h τ k)

include s in
theorem position_bounds (w : Path) (hu : |u| ≤ R) (hxy : x ≤ y) :
    (1-R*|k|)*(y-x) ≤ (y + u*pathBend h τ k w y) - (x + u*pathBend h τ k w x) ∧
    (y + u*pathBend h τ k w y) - (x + u*pathBend h τ k w x) ≤ (1+R*|k|)*(y-x) := by
  have he := mul_le_mul hu
    (pathBend_sub_of_le k w s.step s.shoulder s.short hxy)
    (abs_nonneg _) s.radius.le
  rw [← abs_mul] at he
  constructor <;> linarith only [(abs_le.mp he).1, (abs_le.mp he).2]

include s in
theorem position_mono (w : Path) (hu : |u| ≤ R) :
    StrictMono (fun x => x + u * pathBend h τ k w x) := by
  intro x y hxy
  exact sub_pos.mp ((mul_pos (sub_pos.mpr s.subluminal) (sub_pos.mpr hxy)).trans_le
    (s.position_bounds w hu hxy.le).1)

include s in
theorem position_surjective (w : Path) (u : ℝ) :
    Function.Surjective (fun x => x + u * pathBend h τ k w x) := by
  intro z
  let a := min z 0
  let b := max (z - u*endBend h τ k w) (duration h w)
  have ha : a ≤ 0 := min_le_right _ _
  have hb : duration h w ≤ b := le_max_right _ _
  have hab := ha.trans ((duration_nonneg s.step.le w).trans hb)
  have hs := (mul_pos s.shoulder s.step).le
  have h₁ := (before k w s.step s.shoulder s.short (ha.trans hs)).1
  have h₂ := (after k w s.step s.shoulder s.short ((sub_le_self _ hs).trans hb)).1
  have he : z ∈ Icc (a + u * pathBend h τ k w a) (b + u * pathBend h τ k w b) := by
    rw [h₁,h₂,mul_zero,add_zero]
    exact ⟨min_le_left _ _, sub_le_iff_le_add.mp (le_max_left _ _)⟩
  obtain ⟨p,_,hp⟩ := intermediate_value_Icc hab
    (show Continuous (fun x => x + u * pathBend h τ k w x) by fun_prop).continuousOn he
  exact ⟨p,hp⟩

/-- The inverse is continuous by the order topology. -/
def position (w : Path) {u : ℝ} (hu : |u| ≤ R) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (s.position_mono w hu) (s.position_surjective w u)

theorem position_apply (w : Path) (hu : |u| ≤ R) (x : ℝ) :
    s.position w hu x = x + u * pathBend h τ k w x := rfl

theorem position_before (w : Path) (hu : |u| ≤ R) (hx : x ≤ τ*h) :
    s.position w hu x = x := by
  rw [position_apply, (before k w s.step s.shoulder s.short hx).1, mul_zero, add_zero]

theorem position_after {w : Path} (hw : Path.Straight w) (hu : |u| ≤ R)
    (hx : duration h w - τ*h ≤ x) : s.position w hu x = x := by
  obtain ⟨m,hm⟩ := hw
  rw [position_apply, (after k w s.step s.shoulder s.short hx).1]
  simp [endBend, Path.coords, hm, Path.horizontal]

def top (w : Path) : ℝ ≃o ℝ := s.position w (abs_of_pos s.radius).le

def bottom (w : Path) : ℝ ≃o ℝ := s.position w (u := -R) (by rw [abs_neg, abs_of_pos s.radius])

theorem top_apply (w : Path) (x : ℝ) :
    s.top w x = x + R * pathBend h τ k w x := rfl

theorem bottom_apply (w : Path) (x : ℝ) :
    s.bottom w x = x - R * pathBend h τ k w x := by
  rw [bottom, position_apply, neg_mul, sub_eq_add_neg]

end Speed
end UniqueCFT.Entropy.Pulse
end
