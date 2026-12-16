module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Rectangles in the transverse and longitudinal coordinates of the
horizontal plane. The side lengths are independent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set

def lineBox (x y ℓ t : ℝ) : Set ℂ :=
  {z | x < z.re ∧ z.re < x + ℓ ∧ y < z.im ∧ z.im < y + t}

theorem isOpen_lineBox (x y ℓ t : ℝ) : IsOpen (lineBox x y ℓ t) := by
  simp only [lineBox, ofPred_and]
  repeat' first | apply IsOpen.inter | exact isOpen_lt (by fun_prop) (by fun_prop)

theorem isBounded_lineBox (x y ℓ t : ℝ) : Bornology.IsBounded (lineBox x y ℓ t) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨|x| + |ℓ| + (|y| + |t|),?_⟩
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  exact add_le_add (abs_le.mpr ⟨by linarith [neg_le_abs x, abs_nonneg ℓ],
    by linarith [le_abs_self x,le_abs_self ℓ]⟩)
    (abs_le.mpr ⟨by linarith [neg_le_abs y,abs_nonneg t],
      by linarith [le_abs_self y,le_abs_self t]⟩)

theorem lineBox_inside {x y ℓ t d : ℝ} (hd : 0 < d) :
    lineBox x y ℓ t ⊆ lineBox (x-d) (y-d) (ℓ+2*d) (t+2*d) := by
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem lineBox_disjoint (x y ℓ t : ℝ) {d : ℝ} (hd : 0 < d) :
    Disjoint (lineBox x y ℓ t) (closure (lineBox (x-d) (y-d) (ℓ+2*d) (t+2*d)))ᶜ :=
  disjoint_left.mpr fun _ hx hy => hy (subset_closure (lineBox_inside hd hx))

end UniqueCFT.Geometry.Pulse
end
