module

public import UniqueCFT.Lattice.Strip.Window.Comparison.Finite
public import UniqueCFT.Entropy.Kosaki.TensorUniform

/-!
# Physical comparison words from real tensor bicommutants

The tensor sums approximate both actions on a finite set. Each sum
is realized by one-sided matrix recoveries on the prescribed cores.
The cutoff gives a common bound even when the expansion length grows.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Comparison

open Entropy Kosaki Planar QFTModel.Ising3D
open Coupling (globalGerm)
open scoped Topology

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {u v i j : Planar.Patch}

theorem of_stages (hu : closure u.window ⊆ i.core) (hv : closure v.window ⊆ j.core)
    (hd : Disjoint (closure i.window) (closure j.window))
    {V : ℕ → Finset PlaneSite}
    (hvol : ∀ n, i.windowSites r.limit.1 n ∪ j.windowSites r.limit.1 n ⊆ V n)
    (hV : Germ.Exhausts a V)
    (ha : let L := Germ.actual r (Buffer.patches r.limit.1 i j hd V hvol) hV
          ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation L.model (StrongApproximation L.compare) δ))
    {x : Germ.Plane μ →L[ℝ] Germ.Plane μ}
    (hx : x ∈ (Set.image2 (Germ.tensor μ).act (stage r u : Set _) (stage r v : Set _)).centralizer.centralizer) :
    let L := Germ.actual r (Buffer.patches r.limit.1 i j hd V hvol) hV
    let D := Records.ofRealization r
    Nonempty (ComparisonWords L.model (StrongApproximation L.compare) x L.vacuum
      (vacuum globalGerm μ.toMeasure) (D.net i.window) (D.net j.window)) := by
  let b := Buffer.patches r.limit.1 i j hd V hvol
  let L := Germ.actual r b hV
  have hsep : Disjoint i.core j.core :=
    hd.mono (i.inside.trans subset_closure) (j.inside.trans subset_closure)
  have := L.separable
  refine words L.trace ha L.coupled.coupling.contractive
    (StrongApproximation.pair L.coupled.coupling.contractive L.coupled.coupling.asymptotic_inner)
    L.strong_vacuum ?_
  intro s ε hε
  obtain ⟨k, X, Y, hX, hY, hk, he⟩ := (Germ.tensor μ).exists_uniform hx s hε
  exact ⟨_, finite r b hV hu hv hsep (contains r i) (contains r j) hX hY, hk, he⟩

end UniqueCFT.StripWindow.Comparison

end
