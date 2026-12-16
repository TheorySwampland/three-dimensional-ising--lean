module

public import UniqueCFT.Lattice.Strip.Window.OddsComposite
public import UniqueCFT.Lattice.Strip.Window.OddsTrace
public import UniqueCFT.Lattice.Strip.Window.OddsEdges
import Mathlib.Tactic.Linarith

/-! Traces for arbitrary finite Boolean combinations of bounded moving
records. In particular all four tests used at every step of the square
partition are genuine traces on the original realization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood.RegularRecord

open Entropy Narrow Set Filter Metric Bornology QFTModel.Ising3D Coupling

variable {a : ℕ → ℝ} {l δ : ℝ} {S E F : ℕ → Finset PlaneSite}
    {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

theorem piece (h : RegularRecord a S) (hl : 0 < l) (i : PlaneSite) :
    RegularRecord a (squarePiece a l i S) := by
  apply h.filter {z | Germ.index l z = i} (compact_squareLevel _ _)
    (cover_squareLevel _ (half_pos hl)) (frontier_squareIndex hl i)
  exact fun _ _ => Finset.mem_filter

theorem pieces (h : RegularRecord a S) (hl : 0 < l) (J : Finset PlaneSite) :
    RegularRecord a (squareUnion a l J S) :=
  biUnion J (fun i => squarePiece a l i S) (fun i _ => h.piece hl i)

theorem inner (h : RegularRecord a E) (hl : 0 < l) (hd : δ ≤ l / 8) (i : PlaneSite) :
    RegularRecord a (squareInner a l i δ E) := by
  have hr : 0 < 3 * l / 2 - δ := by linarith
  apply h.filter {z | dist (Germ.lift z) (Germ.lift (Germ.center l i)) ≤ 3 * l / 2 - δ}
    (compact_squareLevel _ _) (cover_squareLevel _ hr)
    (frontier_le_subset_eq (continuous_squareDist _) continuous_const)
  intro n j
  rw [squareInner, Finset.mem_filter, squareDist_eq]
  rfl

theorem outer (h : RegularRecord a E) (hl : 0 < l) (i : PlaneSite) :
    RegularRecord a (squareOuter a l i E) := by
  have hr : 0 < 3 * l / 2 := by linarith
  apply h.filter {z | 3 * l / 2 ≤ dist (Germ.lift z) (Germ.lift (Germ.center l i))}
    (compact_squareLevel (Germ.center l i) _) (cover_squareLevel _ hr) ?_
  · intro n j
    rw [squareOuter, Finset.mem_filter, squareDist_eq]
    rfl
  · intro x hx
    exact (frontier_le_subset_eq continuous_const (continuous_squareDist _) hx).symm

theorem square_tests (hs : RegularRecord a S) (he : RegularRecord a E)
    (hf : RegularRecord a F) (r : UniqueCFT.Transfer.Realization ν p a μ)
    (hl : 0 < l) (i : PlaneSite) : SquareTests a l i S E F (Traced r) := by
  intro δ _ hd
  have hx := he.inner hl hd i
  have hy := he.outer hl i
  exact ⟨(hs.union hx).traced r, hx.traced r, hy.traced r, (hy.union hf).traced r⟩

theorem piece_tests (hs : RegularRecord a S) (he : RegularRecord a E)
    (hf : RegularRecord a F) (r : UniqueCFT.Transfer.Realization ν p a μ)
    (hl : 0 < l) (I : Finset PlaneSite) : PieceTests a l I S E F (Traced r) := by
  intro J _ i _ _
  exact (hs.piece hl i).square_tests ((hs.pieces hl J).union he) hf r hl i

/-- Any positive physical margin from the fixed near region suffices.
The extra record E may include all previously revealed spins. -/
theorem ratio_and_bounds (hS : RegularRecord a S) (hE : RegularRecord a E)
    (hF : RegularRecord a F) (r : UniqueCFT.Transfer.Realization ν p a μ)
    {U : Set ℂ} (hU : IsBounded U) (hl : 0 < l)
    (hs : ∀ᶠ n in atTop, ∀ j ∈ S n, planarPoint (a n) j ∈ U)
    (hf : ∀ᶠ n in atTop, ∀ j ∈ F n, ∀ z ∈ U,
      2 * l ≤ dist (latticePoint (a n) (planeEmbed j)) (Germ.lift z)) :
    AlongRatio ν (law μ) (sample r) S E F ∧ ∃ C : ℝ, 1 ≤ C ∧ Bounded (planeLaw ν) S F C :=
  (hS.piece_tests hE hF r hl (Germ.cells hU hl)).ratio_and_bounds hU hl hf hs

end UniqueCFT.StripWindow.Likelihood.RegularRecord
end
