module

public import UniqueCFT.Lattice.Strip.Window.Comparison.Side
public import UniqueCFT.Lattice.Strip.Window.Comparison.Product

/-! Every finite sum of tensor products from the two inner stages
has a matrix witness on the two buffered cores. The three evaluations
are computed in the same physical volumes as the strong approximation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Comparison

open Entropy Kosaki Planar Filter QFTModel.Ising3D Interior
open ContinuousLinearMap
open Coupling (globalGerm)
open scoped Topology Matrix Kronecker

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {u v i j : Planar.Patch}

theorem finite {P : ℕ → Pair} (b : ∀ n, Buffer (P n))
    (hV : Germ.Exhausts a (fun n => (b n).volume))
    (hu : closure u.window ⊆ i.core) (hv : closure v.window ⊆ j.core)
    (hd : Disjoint i.core j.core)
    (hs : Single.Contains r (fun n => (P n).first) i.core)
    (ht : Single.Contains r (fun n => (P n).second) j.core)
    {k : ℕ} {x y : Fin k → Single.Plane μ →L[ℝ] Single.Plane μ}
    (hx : ∀ t, x t ∈ stage r u) (hy : ∀ t, y t ∈ stage r v) :
    let L := Germ.actual r b hV
    let D := Records.ofRealization r
    Witness L.table L.compare (vacuum globalGerm μ.toMeasure)
      (D.net i.window) (D.net j.window) (∑ t, (Germ.tensor μ).act (x t) (y t)) := by
  let a₁ := fun n => Finset.subset_union_left.trans (b n).contain
  let a₂ := fun n => Finset.subset_union_right.trans (b n).contain
  let d := fun n => (P n).disjoint
  choose A hA eA fA using fun t => extension r hu (hx t)
  choose B hB eB fB using fun t => extension r hv (hy t)
  choose X _ hX using fun t => Single.strong_closure r a₁ hV hs (fA t)
  choose Y _ hY using fun t => Single.strong_closure r a₂ hV ht (fB t)
  have hc := (magnetic μ).commutes
    (((Records.ofRealization r).local_of_limit (ν := ν) r.limit).locality hd)
    (generated_le r i.core) (generated_le r j.core)
  have fa (t) : Nearby (Single.Generated r i.core) (x t) := fA t
  have fb (t) : Nearby (Single.Generated r j.core) (y t) := fB t
  dsimp only
  rw [← magnetic_vacuum]
  refine witness (T := fun t n => X t n ⊗ₖ Y t n) hA hB eA eB (Single.one μ)
    (fun t => product r b hV (hX t) (hY t)) ?_ ?_ ?_
  · exact fun t => tendsto_joint r d a₁ a₂ hV (hX t) (hY t)
  · exact fun s t => tendsto_domain r d a₁ a₂ hV (hX s) (hY s) (hX t) (hY t)
      ((fa s).commutes (fb s) hc) ((fa t).commutes (fb s).adj hc)
  · exact fun s t => tendsto_range r d a₁ a₂ hV (hX s) (hY s) (hX t) (hY t)

end UniqueCFT.StripWindow.Comparison

end
