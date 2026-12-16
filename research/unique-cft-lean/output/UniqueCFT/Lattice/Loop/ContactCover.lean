module

public import UniqueCFT.Lattice.Narrow.Separator
import Mathlib.Tactic.Linarith

/-!
Replace the neighborhood of each transverse cut by finitely many disks.
An inner and an outer estimate suffice for all costs. The new boundary
is rectifiable even when the cut is only a bounded set of points.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Metric Set Narrow Bornology

structure CutCover (A : Set ℂ) (δ : ℝ) where
  region : Set ℂ
  inner : thickening δ A ⊆ region
  outer : region ⊆ thickening (2*δ) A
  bounded : IsBounded region
  cover : CurveCover (frontier region)

theorem exists_cutCover {A : Set ℂ} {δ : ℝ} (ha : IsBounded A) (hp : 0 < δ) :
    Nonempty (CutCover A δ) := by
  have ht := ha.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨P,hP,hf,hc⟩ := Metric.finite_approx_of_totallyBounded ht δ hp
  let U := ⋃ z ∈ P, ball z (2*δ)
  refine ⟨U,?_,?_,(isBounded_biUnion hf).mpr fun _ _ => isBounded_ball,?_⟩
  · intro z hz
    obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
    obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (hc hw)
    exact mem_iUnion₂.mpr ⟨x,hx,mem_ball.mpr
      ((dist_triangle z w x).trans_lt (by linarith only [hd,mem_ball.mp hx']))⟩
  · intro z hz
    obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp hz
    exact mem_thickening_iff.mpr ⟨x,hP hx,hx'⟩
  have hs : frontier U ⊆ ⋃ x ∈ P, sphere x (2*δ) := by
    intro z hz
    obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp
      (hf.frontier_biUnion_subset (fun x => ball x (2*δ)) hz)
    exact mem_iUnion₂.mpr ⟨x,hx,frontier_ball_subset_sphere hx'⟩
  apply CurveCover.mono _ hs
  simpa only [hf.mem_toFinset] using CurveCover.biUnion hf.toFinset
    (f := fun x => sphere x (2*δ)) (fun x _ => CurveCover.sphere x (2*δ))

end UniqueCFT.Entropy.Sweep.Curve
end
