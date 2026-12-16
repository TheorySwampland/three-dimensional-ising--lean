module

public import UniqueCFT.Geometry.Sector.Region
public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.Linarith

/-!
# Four independent choices on the two halves of an angular cut

The order of the arguments is 11, 01, 10, 00. The first index changes
the left half and the second changes the right half. All four cuts use
the same lower bound, quadratic roof and vertical cutoff.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge

structure Fits (c t z : ℝ) (F : Profile) : Prop where
  continuous : Continuous F
  lower : ∀ y, c ≤ F y
  upper : F ≤ parabola t z c

structure Corners (c t z : ℝ) (A B C D : Profile) : Prop where
  fit11 : Fits c t z A
  fit01 : Fits c t z B
  fit10 : Fits c t z C
  fit00 : Fits c t z D
  left₁ : ∀ y, y ≤ z → A y = C y
  left₀ : ∀ y, y ≤ z → B y = D y
  right₁ : ∀ y, z ≤ y → A y = B y
  right₀ : ∀ y, z ≤ y → C y = D y

/-- Changes are confined to compact subsets of the two open half axes. -/
def Trimmed (c t z : ℝ) (F : Profile) : Prop :=
  ∃ δ M : ℝ, 0 < δ ∧ ∀ y : ℝ, |y-z| ≤ δ ∨ M ≤ |y-z| → F y = parabola t z c y

variable {c t z : ℝ} {F A B C D : Profile}

theorem Fits.center (h : Fits c t z F) : F z = c := by
  exact le_antisymm (by simpa [parabola] using h.upper z) (h.lower z)

theorem Fits.roof (ht : 0 < t) (c z : ℝ) : Fits c t z (parabola t z c) :=
  ⟨by unfold parabola; fun_prop, fun _ => le_add_of_nonneg_right
    (mul_nonneg ht.le (sq_nonneg _)), le_rfl⟩

theorem Corners.map {a b u : ℝ} (k : Corners c t z A B C D) (T : Profile → Profile)
    (h : ∀ F, Fits c t z F → Fits a b u (T F))
    (h₁ : ∀ F G : Profile, (∀ y, y ≤ z → F y = G y) → ∀ y, y ≤ u → T F y = T G y)
    (h₂ : ∀ F G : Profile, (∀ y, z ≤ y → F y = G y) → ∀ y, u ≤ y → T F y = T G y) :
    Corners a b u (T A) (T B) (T C) (T D) :=
  ⟨h _ k.fit11, h _ k.fit01, h _ k.fit10, h _ k.fit00, h₁ _ _ k.left₁, h₁ _ _ k.left₀,
    h₂ _ _ k.right₁, h₂ _ _ k.right₀⟩

end UniqueCFT.Geometry.Sector
end
