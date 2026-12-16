module

public import UniqueCFT.Lattice.Strip.Window.OddsAnnulus
import Mathlib.Tactic.Linarith

/-! Fixed square labels for a bounded planar record. Each processed
piece joins the conditioning set for later pieces. These sets are
specified explicitly so only their actual traces need to be recovered. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow Filter QFTModel.Ising3D

def squarePiece (a : ℕ → ℝ) (l : ℝ) (i : PlaneSite)
    (S : ℕ → Finset PlaneSite) (n : ℕ) : Finset PlaneSite :=
  (S n).filter (fun j => Germ.index l (a n • Sweep.position (1, 0) j) = i)

def squareUnion (a : ℕ → ℝ) (l : ℝ) (J : Finset PlaneSite)
    (S : ℕ → Finset PlaneSite) (n : ℕ) : Finset PlaneSite :=
  J.biUnion (fun i => squarePiece a l i S n)

def squarePins (a : ℕ → ℝ) (l : ℝ) (J : Finset PlaneSite)
    (S E : ℕ → Finset PlaneSite) (n : ℕ) : Finset PlaneSite :=
  squareUnion a l J S n ∪ E n

variable {a : ℕ → ℝ} {l : ℝ} {i j : PlaneSite} {S E F : ℕ → Finset PlaneSite}
    {U : Set ℂ} {n : ℕ}

theorem squarePiece_inside (hl : 0 < l) (hj : j ∈ squarePiece a l i S n) :
    squareDist (a n) l i j ≤ l / 2 := by
  have he : Germ.index l (a n • Sweep.position (1, 0) j) = i := (Finset.mem_filter.mp hj).2
  rw [squareDist_eq, ← he]
  exact Germ.dist_index hl _

theorem squarePiece_outside (hU : Bornology.IsBounded U) (hl : 0 < l)
    (hi : i ∈ Germ.cells hU hl)
    (hj : ∀ z ∈ U, 2 * l ≤ dist (latticePoint (a n) (planeEmbed j)) (Germ.lift z)) :
    3 * l / 2 ≤ squareDist (a n) l i j := by
  obtain ⟨z, hz, he⟩ := (Germ.mem_cells hU hl).mp hi
  rw [← he, squareDist]
  have hd := dist_triangle_right (latticePoint (a n) (planeEmbed j))
    (Germ.lift z) (Germ.lift (Germ.center l (Germ.index l z)))
  linarith only [hd, hj z hz, Germ.dist_index hl z]

theorem squareUnion_eq (hU : Bornology.IsBounded U) (hl : 0 < l)
    (hs : ∀ j ∈ S n, a n • Sweep.position (1, 0) j ∈ U) :
    squareUnion a l (Germ.cells hU hl) S n = S n := by
  ext j
  simp only [squareUnion, squarePiece, Finset.mem_biUnion, Finset.mem_filter]
  refine ⟨fun ⟨_, _, h, _⟩ => h, fun h => ?_⟩
  exact ⟨_, (Germ.mem_cells hU hl).mpr ⟨_, hs j h, rfl⟩, h, rfl⟩

/-- The only traces required are those associated with one piece and
a finite union of earlier pieces. -/
def PieceTests (a : ℕ → ℝ) (l : ℝ) (I : Finset PlaneSite)
    (S E F : ℕ → Finset PlaneSite) (P : (ℕ → Finset PlaneSite) → Prop) : Prop :=
  ∀ J ⊆ I, ∀ i ∈ I, i ∉ J →
    SquareTests a l i (squarePiece a l i S) (squarePins a l J S E) F P

theorem PieceTests.cuts {P : (ℕ → Finset PlaneSite) → Prop}
    (hU : Bornology.IsBounded U) (hl : 0 < l)
    (h : PieceTests a l (Germ.cells hU hl) S E F P) (hp : ∀ᶠ n in atTop, 0 < a n)
    (hf : ∀ᶠ n in atTop, ∀ j ∈ F n, ∀ z ∈ U,
      2 * l ≤ dist (latticePoint (a n) (planeEmbed j)) (Germ.lift z))
    {J : Finset PlaneSite} (hJ : J ⊆ Germ.cells hU hl) (hi : i ∈ Germ.cells hU hl)
    (hnot : i ∉ J) :
    RadialCuts a (fun _ => (1, 0)) (squarePiece a l i S) (squarePins a l J S E) F P :=
  radialCuts_square hp hl (.of_forall fun _ _ hj => squarePiece_inside hl hj)
    (hf.mono fun _ hn j hj => squarePiece_outside hU hl hi (hn j hj)) (h J hJ i hi hnot)

end UniqueCFT.StripWindow.Likelihood
end
