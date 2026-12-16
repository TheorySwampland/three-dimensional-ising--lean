module

public import UniqueCFT.Lattice.Mirror.Cover.Shell
public import UniqueCFT.Lattice.Mirror.Single
public import UniqueCFT.Lattice.Mirror.Odd
public import UniqueCFT.Lattice.Mirror.Outer
import UniqueCFT.Lattice.Mirror.Restriction

/-! Restrict the terminal sets of a disagreement crossing to the open
side. All boundary observables are still read on the full shell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open RandomCurrent RandomCurrent.Graph

variable {N r R : ℕ} {i : Fin 3}

theorem frontShell_inter_side (N : ℕ) (i : Fin 3) (r : ℕ) :
    frontShell N i r ∩ (foldedBox N i).side = upperShell N i r := by
  ext y
  simp only [Finset.mem_inter, mem_frontShell, foldedBox_mem_side, mem_upperShell]
  omega

theorem disjoint_frontShell (N : ℕ) (i : Fin 3) (hne : r ≠ R) :
    Disjoint (frontShell N i r) (frontShell N i R) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    hne ((mem_frontShell.mp hx).1.symm.trans (mem_frontShell.mp hy).1)

/-- Disagreement sites never lie in the fixed plane. Distinct radii
exclude a zero-length path from a fixed vertex to itself. -/
theorem disagree_frontShell (N : ℕ) (i : Fin 3) (hne : r ≠ R) :
    disagree (foldedBox N i) (frontShell N i r) (frontShell N i R) =
      disagree (foldedBox N i) (upperShell N i r) (upperShell N i R) := by
  apply congrArg (sectorAvg (foldedBox N i))
  funext S
  unfold disagreeAt
  rw [fk_clip _ (disjoint_frontShell N i hne) Finset.sdiff_subset, frontShell_inter_side,
    frontShell_inter_side]

/-- The reflection of the closed half-shell completes the original shell. -/
theorem OnShell.reads {F : (↥(box N) → Bool) → ℝ} (hf : OnShell r F) (i : Fin 3) :
    Reads (reflectBoth (foldedBox N i) (frontShell N i r)) F := by
  intro σ τ h
  exact hf σ τ fun x hx => h x (reflectBoth_frontShell.mpr hx.symm)

variable {F H : (↥(box N) → Bool) → ℝ}

/-- A mirror-odd observable needs only the open-shell crossing. -/
theorem odd_frontShell (hne : r ≠ R) (hf : ∀ σ, |F σ| ≤ 1) (hh : ∀ σ, |H σ| ≤ 1)
    (hfr : OnShell r F) (hhr : OnShell R H)
    (ho : ∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ) :
    |spinAvg (fun σ => weight (graph (box N)) Finset.univ σ * (F σ * H σ))| ≤
      (foldedBox N i).vacuum * disagree (foldedBox N i) (upperShell N i r)
        (upperShell N i R) := by
  rw [← disagree_frontShell N i hne, ← foldedBox_full N i]
  exact odd_bound (foldedBox N i) (F := F) (H := H) (U := frontShell N i r)
    (W := frontShell N i R) (splits_foldedBox N i) (frontShell_subset N i r)
    (frontShell_subset N i R) hf hh (hfr.reads i) (hhr.reads i) ho

/-- With spin-flip symmetry one also needs a closed-shell crossing. -/
theorem even_odd_frontShell (hne : r ≠ R) (hf : ∀ σ, |F σ| ≤ 1) (hh : ∀ σ, |H σ| ≤ 1)
    (hfr : OnShell r F) (hhr : OnShell R H)
    (ho : ∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ)
    (he : ∀ σ, F (fun x => !(σ x)) = F σ) :
    |spinAvg (fun σ => weight (graph (box N)) Finset.univ σ * (F σ * H σ))| ≤
      (foldedBox N i).vacuum * (agree (foldedBox N i) (frontShell N i r) (frontShell N i R) *
        disagree (foldedBox N i) (upperShell N i r) (upperShell N i R)) := by
  rw [← disagree_frontShell N i hne, ← foldedBox_full N i]
  exact even_odd_bound (foldedBox N i) (F := F) (H := H) (U := frontShell N i r)
    (W := frontShell N i R) (splits_foldedBox N i) (frontShell_subset N i r)
    (frontShell_subset N i R) hf hh (hfr.reads i) (hhr.reads i) ho he

end UniqueCFT.Mirror
end
