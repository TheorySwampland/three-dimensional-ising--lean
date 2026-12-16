module

public import UniqueCFT.Lattice.Strip.Window.Comparison.Proof
public import UniqueCFT.Lattice.Strip.Window.Dual
public import UniqueCFT.Lattice.Planar.Mixed.Stage

/-! The larger physical cores only support the finite matrix
approximation. Each continuum trial stays in the prescribed smaller
stage and therefore in the mixed algebra of its core and window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Kosaki Planar Filter QFTModel.Ising3D Interior Comparison
open ContinuousLinearMap
open Coupling (globalGerm)
open scoped Topology Matrix Kronecker

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {u v i j : Planar.Patch}

theorem extension_mixed {x : Single.Plane μ →L[ℝ] Single.Plane μ}
    (hu : closure u.window ⊆ i.core) (hx : x ∈ stage r u) :
    ∃ T ∈ (Records.ofRealization r).mixed u.core u.window,
      (magnetic μ).Extends T x ∧ Single.FiniteClosure r i.core x := by
  obtain ⟨T,_,he,hf⟩ := extension r hu hx
  obtain ⟨Y,hY,hy⟩ := hx
  have ht : T = Y := (magnetic μ).ext_lift fun v => (he v).trans (hy v).symm
  subst T
  exact ⟨Y,(Records.ofRealization r).stage_le_mixed (ν := ν) r.limit _ hY,hy,hf⟩

theorem finite_mixed {P : ℕ → Pair} (b : ∀ n, Buffer (P n))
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
      (D.mixed u.core u.window) (D.mixed v.core v.window) (∑ t, (Germ.tensor μ).act (x t) (y t)) := by
  let a₁ := fun n => Finset.subset_union_left.trans (b n).contain
  let a₂ := fun n => Finset.subset_union_right.trans (b n).contain
  let d := fun n => (P n).disjoint
  choose A hA eA fA using fun t => extension_mixed r hu (hx t)
  choose B hB eB fB using fun t => extension_mixed r hv (hy t)
  choose X _ hX using fun t => Single.strong_closure r a₁ hV hs (fA t)
  choose Y _ hY using fun t => Single.strong_closure r a₂ hV ht (fB t)
  have hc := (magnetic μ).commutes
    (((Records.ofRealization r).local_of_limit (ν := ν) r.limit).locality hd)
    (Interior.generated_le r i.core) (Interior.generated_le r j.core)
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


theorem mixed_words (hu : closure u.window ⊆ i.core) (hv : closure v.window ⊆ j.core)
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
      (vacuum globalGerm μ.toMeasure) (D.mixed u.core u.window) (D.mixed v.core v.window)) := by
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
  exact ⟨_, finite_mixed r b hV hu hv hsep (contains r i) (contains r j) hX hY, hk, he⟩


end UniqueCFT.StripWindow.Mixed
end
