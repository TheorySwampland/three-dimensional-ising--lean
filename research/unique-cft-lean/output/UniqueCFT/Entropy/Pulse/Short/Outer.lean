module

public import UniqueCFT.Entropy.Pulse.Short.AffineRejoin
public import UniqueCFT.Entropy.TypeI.Outer
public import UniqueCFT.Entropy.TypeI.Annulus
public import UniqueCFT.Geometry.Pulse.RailCover
import Mathlib.Tactic.Linarith

/-! Recovering the outer plane from the two sides of an affine cut.
The horizontal annulus is held fixed. A split across it localizes
the recovery to the complement of the smaller disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Aperture

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord.Algebra Set Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {w : ℝ} {f g : Profile} {z : ℂ} {T : VonNeumannAlgebra H}

private theorem plane_square (h : AffineRemote w g) (hz : z ∈ ball (0 : ℂ) (2*w))
    (hu : z.im ≠ 0) (x : ℝ) : spacelike (plane z) (0,x,g x) := by
  by_cases he : g x = 0
  · simp only [spacelike,plane,he,sub_zero]
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hu) (sq_nonneg _)
  have hn := (mem_ball_zero_iff.mp hz).le
  exact h.project _ ((Complex.abs_re_le_norm z).trans hn)
    ((Complex.abs_im_le_norm z).trans hn) x he

private theorem plane_inside (h : AffineRemote w g) (hz : z ∈ ball (0 : ℂ) (2*w))
    (hu : 0 < z.im) : plane z ∈ region g := by
  have ht := develop_above (a := 0) (f := g) (isOpen_ball.inter (open_above 0))
    (fun _ hy => hy.2) (fun y hy => plane_square h hy.1 (show 0 < y.im from hy.2).ne')
  have he : z ∈ plane ⁻¹' develop (ball (0 : ℂ) (2*w) ∩ above 0) := by
    rw [plane_develop]
    exact ⟨hz,hu⟩
  simpa only [mem_preimage,shiftRail,sub_zero] using ht he

private theorem plane_outside (h : AffineRemote w g) (hz : z ∈ ball (0 : ℂ) (2*w))
    (hu : z.im < 0) : plane z ∈ opposite g := by
  have ht := develop_below (a := 0) (f := g) (isOpen_ball.inter (open_below 0))
    (fun _ hy => hy.2) (fun y hy => plane_square h hy.1 (show y.im < 0 from hy.2).ne)
  have he : z ∈ plane ⁻¹' develop (ball (0 : ℂ) (2*w) ∩ below 0) := by
    rw [plane_develop]
    exact ⟨hz,hu⟩
  simpa only [mem_preimage,shiftRail,sub_zero] using ht he

private theorem patch (h : AffineRemote w g) (k : Small w f)
    (hz : z ∈ ball (0 : ℂ) (2*w)) (he : z ∉ closure (Geometry.Pulse.Short.box w))
    (hu : z.im ≠ 0) :
    plane z ∈ N.localRegion
      (join (N.alg (opposite (g+f))) (N.alg (leftover w g))) := by
  rcases hu.lt_or_gt with hv|hv
  · have hi : opposite g ⊆ opposite (g+f) :=
      preimage_mono (region_anti (neg_le_neg (le_add_of_nonneg_right k.nonneg)))
    exact ⟨_,isOpen_opposite _,hi (plane_outside h hz hv),le_join_left _ _⟩
  have hm : plane z ∈ Geometry.Pulse.Short.outside w := by
    change z ∈ plane ⁻¹' develop (closure (Geometry.Pulse.Short.box w))ᶜ
    rwa [plane_develop]
  exact ⟨_,leftover_open _ _,⟨plane_inside h hz hv,hm⟩,le_join_right _ _⟩

private theorem box_inside (hw : 0 < w) :
    TypeI.Inside (Geometry.Pulse.Short.box w) (ball (0 : ℂ) (3*w/2)) := by
  refine ⟨open_rectangle _ _ _,(bounded_rectangle _ _ _).isCompact_closure,?_⟩
  rw [box_closed hw]
  intro z hz
  rw [mem_ball_zero_iff,← sq_lt_sq₀ (norm_nonneg _) (by positivity),Complex.sq_norm,
    Complex.normSq_apply]
  have hx := pow_le_pow_left₀ (abs_nonneg _) hz.1 2
  rw [sq_abs] at hx
  linarith only [hx,pow_le_pow_left₀ hz.2.1 hz.2.2 2,sq_pos_of_pos hw]

private theorem ball_inside {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    TypeI.Inside (ball (0 : ℂ) u) (ball 0 v) :=
  ⟨isOpen_ball,(isBounded_ball).isCompact_closure,
    by rw [closure_ball (0 : ℂ) hu.ne']; exact closedBall_subset_ball hv⟩

theorem exterior_of_screen [TopologicalSpace.SeparableSpace H]
    (hh : HorizontalRemoval N) (hl : Local N.alg)
    (hs : TypeI.LocalSplit (planeNet N)) (ht : TypeI.ThickDual (planeNet N))
    (h : AffineRemote w g) (k : Small w f)
    (he : N.alg univ ≤ join (N.alg (develop (ball 0 (15*w/8))))
      (meet (N.alg (develop (ball 0 (7*w/4)))).commutant
        (join (N.alg (opposite (g+f))) (N.alg (leftover w g))))) :
    N.alg (Geometry.Pulse.Short.outside w) ≤
      join (N.alg (opposite (g+f))) (N.alg (leftover w g)) := by
  let X := Geometry.Pulse.Short.box w
  let D := ball (0 : ℂ) (3*w/2)
  let W := ball (0 : ℂ) (7*w/4)
  let V := ball (0 : ℂ) (15*w/8)
  let A := ball (0 : ℂ) (2*w)
  let T := join (N.alg (opposite (g+f))) (N.alg (leftover w g))
  have hx : TypeI.Inside X D := box_inside h.pos
  have hd : TypeI.Inside D W := ball_inside (by linarith only [h.pos]) (by linarith only [h.pos])
  have hw : TypeI.Inside W V := ball_inside (by linarith only [h.pos]) (by linarith only [h.pos])
  have hv : TypeI.Inside V A := ball_inside (by linarith only [h.pos]) (by linarith only [h.pos])
  have ho : IsOpen (A \ closure X) := isOpen_ball.sdiff isClosed_closure
  have ha : N.alg (develop (A \ closure X)) ≤ T :=
    hh 0 _ _ ho fun _ hz => patch h k hz.1 hz.2
  have ht' := ht isOpen_ball hx hd hw hv
  rw [planeNet_open _ ho,planeNet_open _ hd.isOpen,planeNet_open _ hv.isOpen] at ht'
  have hs' := hs hw.isOpen hd
  rw [planeNet_open _ hd.isOpen,planeNet_open _ hw.isOpen] at hs'
  have hm : N.alg (develop (closure W)ᶜ) ≤ T := by
    apply hs'.some.recover_outer (N.mono (develop_mono hw.subset)) _
      ((anti ha).trans ht') ((N.mono (subset_univ _)).trans he)
    exact hl _ _ (isOpen_develop hw.isOpen) (isOpen_develop isClosed_closure.isOpen_compl)
      fun _ hu _ hz => spacelike_develop (disjoint_compl_right.mono_left subset_closure) hu hz
  refine hh 0 _ _ isClosed_closure.isOpen_compl ?_
  intro z hz hn
  by_cases hy : z ∈ closure W
  · exact patch h k (hv.subset (hw.sub hy)) hz hn
  have hp : plane z ∈ develop (closure W)ᶜ := by
    change z ∈ plane ⁻¹' develop (closure W)ᶜ
    rwa [plane_develop]
  exact ⟨_,isOpen_develop isClosed_closure.isOpen_compl,hp,hm⟩

end UniqueCFT.Entropy.Pulse.Aperture
end
