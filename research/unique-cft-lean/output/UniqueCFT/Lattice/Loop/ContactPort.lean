module

public import UniqueCFT.Lattice.Loop.ContactGate
public import UniqueCFT.Lattice.Loop.ContactStrip
public import UniqueCFT.Entropy.Curve.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Local components of a cut. At the larger circle the retained disk
is tangent on the inside. At the smaller circle the central window is
outside two disks, so taking its exterior gives two convex crossings
for a second cut. The same formulas apply on the opposite ray after
turning the frame by half a turn.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Real Curve

variable {m D L ρ : ℝ} {o i : Bool} {z w : ℂ}

/-- The first Boolean chooses a radial ray. The second chooses a wing
and always refers to the original signed coordinate. -/
def height (m : ℝ) (o : Bool) (z : ℂ) := orient o (projection z m)

def innerBase (m L ρ : ℝ) (o : Bool) : Set ℂ :=
  {z | |side m z| < ρ/2 ∧ |height m o z-L| < 4*ρ ∧
    L^2 < side m z ^ 2 + height m o z ^ 2 ∧
    (10*ρ)^2 < side m z ^ 2 + (height m o z-(L+12*ρ)) ^ 2}

def innerPiece (m L ρ : ℝ) (o i : Bool) : Set ℂ :=
  {z | ρ/2 < orient i (side m z) ∧ orient i (side m z) < 2*ρ ∧
    |height m o z-L| < 4*ρ}

def rayFrame (m : ℝ) (o : Bool) : Circle := if o then -normalFrame m else normalFrame m

def outerFrame (m D ρ : ℝ) (o : Bool) :=
  frame (rayFrame m o) (Complex.mk 0 (D-ρ))

def outerBase (m D ρ : ℝ) (o : Bool) := outerFrame m D ρ o ⁻¹' ball 0 ρ

def outerPiece (m D ρ : ℝ) (o i : Bool) :=
  outerFrame m D ρ o ⁻¹' (if o = i then rightArm ρ (ρ*3) else leftArm ρ (ρ*3))

theorem height_sq (m : ℝ) (o : Bool) (z : ℂ) :
    side m z ^ 2 + height m o z ^ 2 = ‖z‖ ^ 2 := by
  cases o <;> simp only [height,orient,Bool.false_eq_true,ite_true,ite_false,neg_sq,side_square]

theorem height_dist (m : ℝ) (o : Bool) (z w : ℂ) :
    |height m o z - height m o w| ≤ dist z w := by
  rw [height,height,orient_dist,← radial_eq,← radial_eq,← Complex.sub_im]
  refine (Complex.abs_im_le_norm _).trans_eq ?_
  rw [← dist_eq_norm,(rotation _).isometry.dist_eq]

theorem side_dist (m : ℝ) (z w : ℂ) : |side m z - side m w| ≤ dist z w := by
  rw [side,side,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [← dist_eq_norm,(rotation _).isometry.dist_eq]

theorem outerFrame_coord (m D ρ : ℝ) (o : Bool) (z : ℂ) :
    (outerFrame m D ρ o z).re = orient o (side m z) ∧
    (outerFrame m D ρ o z).im = height m o z - (D-ρ) := by
  unfold outerFrame frame height
  rw [Complex.sub_re,Complex.sub_im,← radial_eq]
  cases o <;> simp [rayFrame,orient,side,rotation_apply]

theorem outerFrame_sq (m D ρ : ℝ) (o : Bool) (z : ℂ) :
    ‖outerFrame m D ρ o z‖ ^ 2 = side m z ^ 2 + (height m o z - (D-ρ)) ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,(outerFrame_coord m D ρ o z).1,
    (outerFrame_coord m D ρ o z).2,← sq,← sq,← sq_abs (orient o _),abs_orient,sq_abs]

theorem mem_outerBase (hρ : 0 < ρ) :
    z ∈ outerBase m D ρ o ↔
    side m z ^ 2 + (height m o z - (D-ρ)) ^ 2 < ρ ^ 2 := by
  rw [outerBase,mem_preimage,mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) hρ.le,
    outerFrame_sq]

theorem outerBase_bound (hz : z ∈ outerBase m D ρ o) :
    |side m z| < ρ ∧ |height m o z - (D-ρ)| < ρ := by
  rw [outerBase,mem_preimage,mem_ball,dist_zero_right] at hz
  have hx := (Complex.abs_re_le_norm _).trans_lt hz
  have hy := (Complex.abs_im_le_norm _).trans_lt hz
  rw [(outerFrame_coord m D ρ o z).1,abs_orient] at hx
  rw [(outerFrame_coord m D ρ o z).2] at hy
  exact ⟨hx,hy⟩

theorem outerPiece_of_rect (hz : 0 < orient i (side m z))
    (hu : orient i (side m z) < ρ*3) (hv : |height m o z - (D-ρ)| < ρ)
    (hn : ρ < ‖outerFrame m D ρ o z‖) : z ∈ outerPiece m D ρ o i := by
  have hm : outerFrame m D ρ o z ∉ closedBall 0 ρ := by
    rwa [mem_closedBall,dist_zero_right,not_le]
  rw [outerPiece,mem_preimage]
  split
  · next he =>
      subst i
      refine ⟨strip_subset_tube _ _ _ ?_,hm⟩
      rw [mem_strip,(outerFrame_coord m D ρ o z).1,(outerFrame_coord m D ρ o z).2]
      exact ⟨hv,hz,hu⟩
  next he =>
    have hne : o = !i := by cases o <;> cases i <;> simp_all
    refine ⟨strip_subset_tube _ _ _ ?_,hm⟩
    rw [mem_strip,(outerFrame_coord m D ρ o z).1,(outerFrame_coord m D ρ o z).2]
    exact ⟨hv,by rw [hne,orient_not]; exact neg_lt_neg hu,
      by rw [hne,orient_not]; exact neg_neg_of_pos hz⟩

end UniqueCFT.Entropy.Sweep.ArcLoop
end
