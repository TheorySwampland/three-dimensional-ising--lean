module

public import UniqueCFT.Lattice.Strip.Window.OddsPiece
public import UniqueCFT.Lattice.Strip.Window.Radial
import UniqueCFT.Lattice.Observation.CellSupport

/-! Physical separation and traces on the four actual records for
each square yield convergence in measure of the original conditional
likelihood along a common further subsequence. The number of pieces is
fixed before the mesh, and the far record need not be bounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow MeasureTheory Filter QFTModel.Ising3D
open Coupling
open scoped Topology

variable {a : ℕ → ℝ} {l : ℝ} {S E F : ℕ → Finset PlaneSite}
    {U : Set ℂ} {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {r : UniqueCFT.Transfer.Realization ν p a μ}

/-- A single constant controls every stage of conditioning, without
multiplying the individual square constants. -/
theorem bounded_of_region (ν : CriticalState) (hU : Bornology.IsBounded U)
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < a n) (hl : 0 < l)
    (hs : ∀ᶠ n in atTop, ∀ j ∈ S n, a n • Sweep.position (1, 0) j ∈ U)
    (hf : ∀ᶠ n in atTop, ∀ j ∈ F n, ∀ z ∈ U,
      2 * l ≤ dist (latticePoint (a n) (planeEmbed j)) (Germ.lift z)) :
    ∃ C : ℝ, 1 ≤ C ∧ Bounded (planeLaw ν) S F C := by
  obtain ⟨η, C, hη, hC, he⟩ := exists_ratio_bound ν hU (mul_pos zero_lt_two hl)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hp, ha.eventually_le_const hη, hs, hf] with n hn hn' hs' hf'
  intro W
  apply he hn hn' hs'
  intro i hi j hj
  have hu := hf' j hj _ (hs' i hi)
  have he' := Germ.lift_planePoint (x := planeEmbed i) (a n) rfl
  rw [Germ.planePoint, point_plane] at he'
  rwa [he', Observation.site_distance hn] at hu

namespace PieceTests

variable (hU : Bornology.IsBounded U) (hl : 0 < l)
    (h : PieceTests a l (Germ.cells hU hl) S E F (Traced r))
    (hf : ∀ᶠ n in atTop, ∀ j ∈ F n, ∀ z ∈ U,
      2 * l ≤ dist (latticePoint (a n) (planeEmbed j)) (Germ.lift z))

include h hf

/-- At an insertion only the pieces already inserted are appended to
the pin set. No convergence is requested for unrelated pin records. -/
theorem partial_ratio {J : Finset PlaneSite} (hJ : J ⊆ Germ.cells hU hl) :
    AlongRatio ν (law μ) (sample r) (squareUnion a l J S) E F := by
  induction J using Finset.induction_on with
  | empty =>
    have hzero : squareUnion a l ∅ S = fun _ => ∅ := by
      funext n
      simp [squareUnion]
    rw [hzero]
    exact AlongRatio.empty _ _ _ _ _
  | @insert i J hi ih =>
    have hsub : J ⊆ Germ.cells hU hl := (Finset.subset_insert i J).trans hJ
    have hii : i ∈ Germ.cells hU hl := hJ (Finset.mem_insert_self i J)
    have hstep := h.cuts hU hl (Eventually.of_forall r.limit.1.1) hf hsub hii hi
    refine ((ih hsub).chain hstep.ratio (fun n => (sample_law r n).measurable)).congr ?_
    exact .of_forall fun n => by
      simp only [squareUnion, Finset.biUnion_insert, Finset.union_comm]

theorem along_ratio
    (hs : ∀ᶠ n in atTop, ∀ j ∈ S n, a n • Sweep.position (1, 0) j ∈ U) :
    AlongRatio ν (law μ) (sample r) S E F :=
  (h.partial_ratio hU hl hf (Finset.Subset.refl _)).congr
    (hs.mono fun _ hn => squareUnion_eq hU hl hn)

theorem ratio_and_bounds
    (hs : ∀ᶠ n in atTop, ∀ j ∈ S n, a n • Sweep.position (1, 0) j ∈ U) :
    AlongRatio ν (law μ) (sample r) S E F ∧ ∃ C : ℝ, 1 ≤ C ∧ Bounded (planeLaw ν) S F C :=
  ⟨h.along_ratio hU hl hf hs,
    bounded_of_region ν hU r.limit.1.2 (Eventually.of_forall r.limit.1.1) hl hs hf⟩

end PieceTests
end UniqueCFT.StripWindow.Likelihood
end
