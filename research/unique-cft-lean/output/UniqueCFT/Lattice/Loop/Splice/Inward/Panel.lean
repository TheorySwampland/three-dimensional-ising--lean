module

public import UniqueCFT.Entropy.Splice.Inward.Cavity
public import UniqueCFT.Lattice.Loop.Splice.Inward.Fill
public import UniqueCFT.Lattice.Curve.RegionGroup
import Mathlib.Tactic.Linarith

/-! The two corners containing the long wing, with and without the
original seams. The added seams lie on the supporting circle or on
the boundary of the apron. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward

open Anchor Set Metric Narrow Curve Geometry.Collar.Chart

def panel (r b s d L : ℝ) (i : Bool) :=
  if i then ground r b s d L ∪ right r b s d ∪ left r b s d L
  else ground r b s d L ∪ left r b s d L

def hull (r b s d L : ℝ) (i : Bool) := ball (pole r) L \ cavity r b s d i

theorem hull_open (r b s d L : ℝ) (i : Bool) : IsOpen (hull r b s d L i) :=
  isOpen_ball.sdiff (closed_cavity r b s d i)

theorem hull_mono (r b s d : ℝ) (i : Bool) {L L' : ℝ} (h : L ≤ L') :
    hull r b s d L i ⊆ hull r b s d L' i :=
  fun _ hz => ⟨ball_subset_ball h hz.1,hz.2⟩

namespace Track

variable (p : Track) {z : ℂ}

def withLength (L : ℝ) (h : 4*p.r ≤ L) : Track := {p with L := L, outer := h}

theorem panel_open (i : Bool) : IsOpen (panel p.r p.b p.s p.d p.L i) := by
  have h := placed p.rad p.b p.s p.d p.L
  cases i
  · exact h.base.union h.right
  exact (h.base.union h.left).union h.right

theorem disk_hull (i : Bool) : disk p.r ⊆ hull p.r p.b p.s p.d p.L i := by
  intro z hz
  have hd : dist z (pole p.r) < p.r := hz
  have hh : ‖z‖^2 + 2*p.r*z.im < 0 := by
    rw [← radial_norm,radial,← shifted_height,height_norm,← dist_eq_norm]
    exact sub_neg.mpr ((sq_lt_sq₀ dist_nonneg p.rad.le).mpr hd)
  refine ⟨mem_ball.mpr (by linarith only [hd,p.outer,p.rad]),?_⟩
  rintro (hu|hu)
  · linarith only [hu,hh,mul_nonneg curvature_pos.le (sq_nonneg ‖z‖)]
  exact hh.not_ge hu.1

theorem trail_hull (i : Bool) : trail p.r p.b p.L ⊆ hull p.r p.b p.s p.d p.L i := by
  intro z hz
  obtain ⟨_,he,ht⟩ := trail_wake hz
  rw [shifted_height,shifted_gap] at he
  rw [shifted_gap] at ht
  refine ⟨mem_ball.mpr (by rw [dist_eq_norm]; exact hz.2.2.2),?_⟩
  rintro (hu|hu)
  · rw [← radial_norm,radial] at hu
    linarith only [he,hu]
  have hb := hu.2.1
  rw [← radial_norm,radial] at hb
  linarith only [ht,hb]

theorem stream_hull (i : Bool) (hz : z ∈ stream p.r p.b) (ha : i = true ∨ z ∈ apron p.s p.d) :
    z ∈ hull p.r p.b p.s p.d p.L i := by
  obtain ⟨he,ht⟩ := p.stream_cap hz
  rw [radial_norm] at he ht
  obtain ⟨hx,hu,hy⟩ := p.front_size hz
  have hd := lower_dist z p.r (by linarith only [(abs_lt.mp hy).1,p.width,p.length])
  rw [abs_of_pos hx] at hd
  refine ⟨mem_ball.mpr (by linarith only [hd,hu,(abs_lt.mp hy).2,p.width,p.outer,p.length]),?_⟩
  rintro (h|⟨_,_,hb,hc⟩)
  · exact he.not_ge h
  rcases ha with hi|hi
  · exact ht.not_ge (hc hi)
  rcases hb with hb|hb
  · exact hb.not_gt ((sq_lt_sq₀ (norm_nonneg _) p.depth.le).mpr (mem_ball_zero_iff.mp hi.1))
  rw [← radial_norm,radial] at hb
  exact (p.apron_above hi).not_ge hb

theorem center_hull (i : Bool) : p.center ⊆ hull p.r p.b p.s p.d p.L i := by
  rintro z (hz|⟨hz|hz,ha⟩)
  · exact p.disk_hull i hz
  · exact p.stream_hull i hz (.inr ha)
  exact p.trail_hull i hz

theorem panel_hull (i : Bool) : panel p.r p.b p.s p.d p.L i ⊆ hull p.r p.b p.s p.d p.L i := by
  cases i
  · exact union_subset (p.center_hull false) (sdiff_subset.trans (p.trail_hull false))
  exact union_subset (union_subset (p.center_hull true)
    (fun _ hz => p.stream_hull true hz.1 (.inl rfl))) (sdiff_subset.trans (p.trail_hull true))

theorem outside_apron (ha : z ∉ apron p.s p.d) : p.d^2 ≤ ‖z‖^2 ∨ ‖z‖^2 ≤ 2*p.s*z.im := by
  by_contra! hh
  apply ha
  refine ⟨mem_ball_zero_iff.mpr ((sq_lt_sq₀ (norm_nonneg _) p.depth.le).mp hh.1),?_⟩
  rw [mem_closedBall,not_le,← sq_lt_sq₀ (p.rad.trans_le p.upper).le dist_nonneg]
  have ht := hh.2
  rw [← radial_norm,radial] at ht
  linarith only [upper_sq z p.s,ht]

theorem hull_seam (i : Bool) :
    CurveCover (hull p.r p.b p.s p.d p.L i \ panel p.r p.b p.s p.d p.L i) := by
  apply ((CurveCover.sphere (pole p.r) p.r).union (apron_cover p.s p.d)).mono
  rintro z ⟨⟨hz,hn⟩,hh⟩
  have ha : z ∉ p.center := by
    intro h
    cases i
    · exact hh (.inl h)
    exact hh (.inl (.inl h))
  refine or_iff_not_imp_left.mpr fun he => ?_
  have he' : dist z (pole p.r) ≠ p.r := mt mem_sphere.mpr he
  have hd : p.r < dist z (pole p.r) :=
    lt_of_le_of_ne (le_of_not_gt fun h => ha (.inl h)) he'.symm
  have hi : z ∉ apron p.s p.d := fun h => ha (p.apron_center h he)
  refine ⟨?_,fun h => hi (interior_subset h)⟩
  by_contra hc
  have ht : 2*p.r*z.im < (curvature-1)*‖z‖^2 := lt_of_not_ge fun h => hn (.inl h)
  rcases lt_or_ge (4*(p.b*p.r)*z.re) (‖z‖^2) with hu|hu
  · have hl : z ∈ left p.r p.b p.s p.d p.L := by
      refine ⟨trail_mem ⟨above p.rad hd,?_,?_⟩ (by rw [← dist_eq_norm]; exact hz),hc⟩
      · rw [shifted_height,shifted_gap]
        rw [← radial_norm,radial] at ht
        linarith only [ht]
      rw [shifted_gap]
      rw [← radial_norm,radial] at hu
      linarith only [hu]
    cases i <;> exact hh (.inr hl)
  apply hn
  refine .inr ⟨?_,hu,p.outside_apron hi,?_⟩
  · rw [← radial_norm,radial,← shifted_height]
    exact (above p.rad hd).le
  intro hi'
  subst i
  by_contra! hf
  rw [← radial_norm] at ht hf
  exact hh (.inl (.inr ⟨p.cap_stream ⟨ht,hf⟩ hd,hc⟩))

theorem hull_inside (i : Bool) :
    hull p.r p.b p.s p.d p.L i ⊆ interior (closure (panel p.r p.b p.s p.d p.L i)) := by
  have ho := hull_open p.r p.b p.s p.d p.L i
  refine interior_maximal (subset_closure.trans ((closure_without_seam ho (p.hull_seam i)).trans
    (closure_mono ?_))) ho
  exact fun _ hz => by_contra fun h => hz.2 ⟨hz.1,h⟩

end Track
end UniqueCFT.Entropy.Sweep.Splice.Inward
end
