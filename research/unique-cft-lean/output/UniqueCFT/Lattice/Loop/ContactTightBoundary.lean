module

public import UniqueCFT.Lattice.Loop.ContactTight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The affine allowance on each side amounts to moving a circle's
center horizontally by half the aperture radius. Its boundary is
therefore still covered by a single round circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve Reverse Narrow

variable {m L ρ : ℝ}

def tightCenter (m L ρ : ℝ) (o b i : Bool) : ℂ :=
  (rotation (normalFrame m)).symm
    (Complex.mk (-(orient i (ρ/2))) (orient o (if b then L+12*ρ else 0)))

def eased (m L ρ : ℝ) (o b i : Bool) (z : ℂ) : ℝ :=
  side m z ^ 2 + high m L ρ o b z ^ 2 + ρ * (orient i (side m z) - ρ/2)

theorem tight_dist (m L ρ : ℝ) (o b i : Bool) (z : ℂ) :
    dist z (tightCenter m L ρ o b i) ^ 2 = eased m L ρ o b i z + 3*ρ^2/4 := by
  rw [← (rotation (normalFrame m)).isometry.dist_eq,tightCenter,
    LinearIsometryEquiv.apply_symm_apply,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,radial_eq]
  cases i <;> cases o <;> cases b <;>
    simp only [eased,high,height,orient,side,ite_true,ite_false,Bool.false_eq_true] <;> ring

theorem eased_wall (m L ρ : ℝ) (o b i : Bool) :
    Wall {z | radius L ρ b ^ 2 < eased m L ρ o b i z} := by
  let c := tightCenter m L ρ o b i
  let R := radius L ρ b ^ 2 + 3*ρ^2/4
  have hp : 0 ≤ R := by unfold R; positivity
  have he : {z | radius L ρ b ^ 2 < eased m L ρ o b i z} =
      {z | Real.sqrt R < dist z c} := by
    ext z
    rw [mem_ofPred_eq,mem_ofPred_eq,← sq_lt_sq₀ (Real.sqrt_nonneg R) dist_nonneg,Real.sq_sqrt hp]
    simp only [c,tight_dist,R,
      add_lt_add_iff_right]
  rw [he]
  apply (CurveCover.sphere c (Real.sqrt R)).mono
  intro z hz
  have hh : Real.sqrt R = dist z c :=
    frontier_lt_subset_eq (continuous_const (y := Real.sqrt R))
      (continuous_id'.dist (continuous_const (y := c))) hz.1
  exact mem_sphere.mpr hh.symm

theorem tightPiece_cover (hL : L ∈ Icc (1/8:ℝ) 12) (hρ : 0 < ρ) (hs : 200*ρ ≤ 1/32)
    (o i : Bool) : CurveCover (frontier (tightPiece m L ρ o i)) := by
  have hi : Wall (innerPiece m L ρ o i) :=
    (innerPiece_cover hL hρ hs o i).mono inter_subset_left
  have he : tightPiece m L ρ o i = innerPiece m L ρ o i ∩
      ({z | radius L ρ false ^ 2 < eased m L ρ o false i z} ∩
      {z | radius L ρ true ^ 2 < eased m L ρ o true i z}) := by
    ext z
    simp only [tightPiece,mem_inter_iff,mem_ofPred_eq,Bool.forall_bool,eased]
  rw [he]
  exact (hi.inter ((eased_wall _ _ _ _ _ _).inter (eased_wall _ _ _ _ _ _))).cover
    fun _ hz => (provisional hL hρ hs).whole_bound (piece_whole hz.1)

theorem tightWhole_cover (hL : L ∈ Icc (1/8:ℝ) 12) (hρ : 0 < ρ) (hs : 200*ρ ≤ 1/32)
    (o : Bool) : CurveCover (frontier (tightWhole m L ρ o)) :=
  cover_union (cover_union (tightPiece_cover hL hρ hs o false) (innerBase_cover hL hρ hs o))
    (tightPiece_cover hL hρ hs o true)

end UniqueCFT.Entropy.Sweep.ArcLoop
end
