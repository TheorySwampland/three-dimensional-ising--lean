module

public import UniqueCFT.Lattice.Collar.Channel
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At an intermediate stage of the opening, only one side of the
original condition is retained in addition to the two support disks.
Its angular divider ends strictly inside those disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy.Sweep.Curve Metric Set Narrow Bornology

variable {B : Set ℂ} {s r t η u ρ δ : ℝ} {z : ℂ} {i : Bool}

def flank (t u : ℝ) (i : Bool) := {z : ℂ | 0 < orient i (across t u z)}

def stage (r t u : ℝ) (B : Set ℂ) (i : Bool) (ρ : ℝ) :=
  pair r t u ρ ∪ ((B \ closedBall (0:ℂ) (r-ρ)) ∩ flank t u i)

theorem cont_across (t u : ℝ) (i : Bool) :
    Continuous (fun z : ℂ => orient i (across t u z)) := by
  cases i <;> simp only [orient,across,Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem pair_open (r t u ρ : ℝ) : IsOpen (pair r t u ρ) := isOpen_ball.union isOpen_ball

theorem pair_curve (r t u ρ : ℝ) : CurveCover (frontier (pair r t u ρ)) :=
  ((pad_curve r t u ρ false).1.union (pad_curve r t u ρ true).1).mono
    ((frontier_union_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))

theorem stage_open (r t u : ℝ) (i : Bool) (ρ : ℝ) (ho : IsOpen B) :
    IsOpen (stage r t u B i ρ) :=
  (pair_open _ _ _ _).union ((ho.sdiff isClosed_closedBall).inter
    (isOpen_lt continuous_const (cont_across _ _ _)))

theorem stage_bound (r t u : ℝ) (i : Bool) (ρ : ℝ) (hb : IsBounded B) :
    IsBounded (stage r t u B i ρ) :=
  (isBounded_ball.union isBounded_ball).union (hb.subset (inter_subset_left.trans sdiff_subset))

theorem Sector.stage_curve (g : Sector t u) (r : ℝ) (i : Bool) (ρ : ℝ)
    (hb : IsBounded B) (hc : CurveCover (frontier B)) :
    CurveCover (frontier (stage r t u B i ρ)) := by
  obtain ⟨R,hR⟩ := hb.closure.exists_norm_le
  have ht := hc.frontier_diff
    ((CurveCover.sphere (0:ℂ) (r-ρ)).mono frontier_closedBall_subset_sphere)
  apply ((pair_curve _ _ _ _).union (ht.union (g.level R 0))).mono
  intro z hz
  rcases frontier_union_subset _ _ hz with hz|hz
  · exact .inl hz.1
  right
  rcases frontier_inter_subset _ _ hz.2 with hz|hz
  · exact .inl hz.1
  right
  have he := frontier_lt_subset_eq (continuous_const (y := 0)) (cont_across t u i) hz.2
  change (0:ℝ) = orient i (across t u z) at he
  exact ⟨by cases i <;> simpa [orient] using he.symm,hR _ (closure_mono sdiff_subset hz.1)⟩

theorem Sector.shell_axis (g : Sector t u) (_hr : ρ < r)
    (hl : r-ρ < ‖z‖) (hu : ‖z‖ < r) (he : across t u z = 0) :
    z ∈ pair r t u ρ := by
  obtain ⟨j,hj⟩ := choose_face z
  have h : along t u z = ‖z‖ := by
    apply (sq_eq_sq₀ _ (norm_nonneg _)).mp
    · simpa [he] using g.radial z
    have hp := g.vertical_coord z
    rw [he,mul_zero,zero_add] at hp
    exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans_eq hp.symm) g.vertical
  refine pair_mem (g.in_pad r ρ hj he ?_)
  rw [h,abs_lt]
  constructor <;> linarith only [hl,hu]

end UniqueCFT.Geometry.Collar.Band
end
