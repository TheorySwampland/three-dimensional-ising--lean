module

public import UniqueCFT.Lattice.Strip.Window.Comparison.Trial
public import UniqueCFT.Lattice.Strip.Window.Interior.Actual
public import UniqueCFT.Lattice.Strip.Window.Density.Patches

/-! A real restriction from the smaller patch has a physical complex
extension in the larger window and a matrix recovery on the core sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Comparison

open Entropy Kosaki Planar Filter QFTModel.Ising3D Interior
open ContinuousLinearMap

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {u i : Planar.Patch}

/-- The real restriction of a single local stage. -/
abbrev stage (u : Planar.Patch) :=
  (magnetic μ).restriction ((Records.ofRealization r).system.stage u)

theorem extension {x : Single.Plane μ →L[ℝ] Single.Plane μ} (hu : closure u.window ⊆ i.core)
    (hx : x ∈ stage r u) :
    ∃ T ∈ (Records.ofRealization r).net i.window, (magnetic μ).Extends T x ∧
      Single.FiniteClosure r i.core x := by
  obtain ⟨T, hT, he⟩ := hx
  have hb : T ∈ (Records.ofRealization r).net i.core :=
    (Records.ofRealization r).system.stage_le (i := u) hu hT
  refine ⟨T, (Records.ofRealization r).system.stage_le (i := u) (hu.trans i.inside) hT, he, ?_⟩
  have hnear := (magnetic μ).re_nearby (net_le r _ hb)
  have he' : (magnetic μ).re T = x := by
    apply ContinuousLinearMap.ext
    intro v
    rw [RealForm.re_apply, he, RealForm.retract]
  rw [he'] at hnear
  exact hnear

theorem contains (i : Planar.Patch) :
    Single.Contains r (i.coreSites r.limit.1) i.core :=
  Single.contains_of_germ r (Eventually.of_forall fun n j hj =>
    (i.mem_coreSites r.limit.1 n j).mpr hj)

theorem matrix {x : Single.Plane μ →L[ℝ] Single.Plane μ}
    {V : ℕ → Finset PlaneSite} (hi : ∀ n, i.coreSites r.limit.1 n ⊆ V n)
    (hv : Germ.Exhausts a V) (hu : closure u.window ⊆ i.core) (hx : x ∈ stage r u) :
    ∃ T ∈ (Records.ofRealization r).net i.window, (magnetic μ).Extends T x ∧
      Nearby (Single.Generated r i.core) x ∧ ∃ X, Single.Approximates r hi hv X x := by
  obtain ⟨T, hT, he, hf⟩ := extension r hu hx
  obtain ⟨X, _, ha⟩ := Single.strong_closure r hi hv (contains r i) hf
  exact ⟨T, hT, he, hf, X, ha⟩

end UniqueCFT.StripWindow.Comparison

end
