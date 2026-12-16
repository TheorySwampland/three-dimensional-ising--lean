module

public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact effect of a null rotation and a horizontal shift on
the cut and an arbitrary perturbation of the upper profile. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Wedge Set

def rebase (x b : ℝ) (g : Profile) (y : ℝ) := g (y+x) - x*b - 2*y*b

def offsetProfile (x : ℝ) (f : Profile) (y : ℝ) := f (y-x)

theorem rebase_add (x b : ℝ) (g f : Profile) :
    rebase x b (offsetProfile x f + g) = f + rebase x b g := by
  funext y
  simp only [rebase, offsetProfile, Pi.add_apply, add_sub_cancel_right]
  ring

theorem rebase_cover (x b : ℝ) {p : Point} (hp : 0 < p.1) (y : ℝ) :
    cover (weylMove (-x) (-b) p) y = rebase x b (cover p) y := by
  simp only [cover, weylMove, nullMove, rebase]
  field_simp
  ring

theorem rebase_raw (x b : ℝ) (g : Profile) :
    weylMove (-x) (-b) ⁻¹' raw (rebase x b g) = raw g := by
  ext p
  change (0 < p.1 ∧ rebase x b g ≤ cover (weylMove (-x) (-b) p)) ↔
    0 < p.1 ∧ g ≤ cover p
  apply and_congr_right
  intro hp
  constructor
  · intro h y
    have he := h (y-x)
    rw [rebase_cover x b hp, rebase, rebase, sub_add_cancel] at he
    linarith only [he]
  · intro h y
    rw [rebase_cover x b hp]
    unfold rebase
    linarith only [h (y+x)]

theorem rebase_region (x b : ℝ) (g : Profile) :
    weylMove (-x) (-b) '' region g = region (rebase x b g) := by
  let F : Point ≃ₜ Point :=
    { toFun := weylMove (-x) (-b)
      invFun := weylMove x b
      left_inv := weylMove_inv x b
      right_inv := by intro p; simpa using weylMove_inv (-x) (-b) p
      continuous_toFun := by unfold weylMove nullMove; fun_prop
      continuous_invFun := by unfold weylMove nullMove; fun_prop }
  change F '' interior (raw g) = interior (raw (rebase x b g))
  rw [← rebase_raw x b g]
  change F '' interior (F ⁻¹' raw (rebase x b g)) = _
  rw [← F.preimage_interior, F.surjective.image_preimage]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem rebase_algebra (S : System H) (x b : ℝ) (g : Profile) :
    conjugate (S.weyl.op (-x) (-b)) (S.net.cut g) = S.net.cut (rebase x b g) := by
  change conjugate _ (S.net.alg (region g)) = _
  rw [S.weyl_image _ _ _ (isOpen_region g), rebase_region]
  rfl

end UniqueCFT.Geometry.RayCut
end
