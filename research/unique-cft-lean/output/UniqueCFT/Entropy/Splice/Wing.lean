module

public import UniqueCFT.Entropy.Collar.Wing
public import UniqueCFT.Entropy.Curve.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fixed open wings on either side of a tangent disk. The two
additional circles are separated except for their common tangency.
Only the backward wing needs a cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Geometry.Collar.Chart

def curvature : ℝ := 10^8

def forward (r b : ℝ) := {z : ℂ | 0 < height r z ∧ height r z < curvature*gap r z ∧
  2*gap r z < b*(2*r*z.re)}

def backward (r b L : ℝ) := {z : ℂ | 0 < height r z ∧ height r z < curvature*gap r z ∧
  2*(b*(2*r*z.re)) < gap r z ∧ ‖z‖ < L}

variable {r b L : ℝ} {z : ℂ}

theorem curvature_pos : 0 < curvature := by unfold curvature; positivity

theorem forward_subset (r b : ℝ) : forward r b ⊆ front r b curvature 1 :=
  fun _ hz => front_of_height curvature_pos.le hz.1 hz.2.1.le hz.2.2.le

theorem backward_subset (r b L : ℝ) : backward r b L ⊆ rear r b curvature :=
  fun _ hz => ⟨hz.1,hz.2.1.le,hz.2.2.1.le⟩

theorem forward_open (r b : ℝ) : IsOpen (forward r b) := by
  have hh : Continuous (height r) := by unfold height; fun_prop
  have hg : Continuous (gap r) := by unfold gap; fun_prop
  exact (isOpen_lt continuous_const hh).inter ((isOpen_lt hh (continuous_const.mul hg)).inter
    (isOpen_lt (continuous_const.mul hg) (continuous_const.mul (continuous_const.mul Complex.continuous_re))))

theorem backward_open (r b L : ℝ) : IsOpen (backward r b L) := by
  have hh : Continuous (height r) := by unfold height; fun_prop
  have hg : Continuous (gap r) := by unfold gap; fun_prop
  exact (isOpen_lt continuous_const hh).inter ((isOpen_lt hh (continuous_const.mul hg)).inter
    ((isOpen_lt (continuous_const.mul
      (continuous_const.mul (continuous_const.mul Complex.continuous_re))) hg).inter
      (isOpen_lt continuous_norm continuous_const)))

theorem forward_bounded (r b : ℝ) : Bornology.IsBounded (forward r b) := by
  apply (isBounded_ball (x := (⟨0,r⟩ : ℂ)) (r := |b*r|)).subset
  intro z hz
  rw [mem_ball,← sq_lt_sq₀ dist_nonneg (abs_nonneg _),sq_abs,← gap_dist]
  have hx := hz.2.2
  rw [gap] at hx ⊢
  linarith only [hx,sq_nonneg (z.re-b*r),sq_nonneg (z.im-r)]

theorem backward_bounded (r b L : ℝ) : Bornology.IsBounded (backward r b L) :=
  (isBounded_ball (x := (0:ℂ)) (r := L)).subset fun _ hz => by
    rw [mem_ball,dist_zero_right]
    exact hz.2.2.2

theorem windows (hr : 0 < r) (b L : ℝ) :
    Curve.Windows (ball 0 r) (backward r b L) (forward r b) := by
  have ht (z : ℂ) (hz : z ∈ ball 0 r) : height r z ≤ 0 :=
    (mem_closed_iff hr).mp (ball_subset_closedBall hz)
  refine ⟨isOpen_ball,backward_open _ _ _,forward_open _ _,isBounded_ball,
    backward_bounded _ _ _,forward_bounded _ _,disjoint_left.mpr fun z hz hh =>
      hh.1.not_ge (ht z hz),disjoint_left.mpr fun z hz hh => hh.1.not_ge (ht z hz),?_⟩
  refine disjoint_left.mpr fun z hz hh => ?_
  linarith only [hz.2.2.1,hh.2.2,gap_nonneg r z]

end UniqueCFT.Entropy.Sweep.Splice
end
