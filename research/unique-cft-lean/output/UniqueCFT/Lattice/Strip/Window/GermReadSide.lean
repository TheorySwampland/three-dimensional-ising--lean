module

public import UniqueCFT.Lattice.Strip.Window.GermReadPair
public import UniqueCFT.Lattice.Strip.Window.Side
public import UniqueCFT.Lattice.Strip.Window.GermReadMargin

/-! Exterior multiplication on either copy, allowing a constant
measurement in the other copy. Geometric disjointness and an exhausting
volume imply the required finite membership. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Entropy.Kosaki Filter MeasureTheory QFTModel.Ising3D Likelihood
open QFTModel.Ising3D.QuantumFieldTheory

namespace Side

variable {a : ℕ → ℝ} {U : ℕ → Finset PlaneSite} (u : Option Planar.Patch)

def window : Set ℂ := u.elim ∅ Planar.Patch.window

theorem bounded_window : Bornology.IsBounded (window u) := by
  cases u with
  | none => exact Bornology.isBounded_empty
  | some p => exact p.bounded

theorem cover_window : Narrow.CurveCover (frontier (window u)) := by
  cases u with
  | none => simpa [window] using Narrow.CurveCover.empty
  | some p => exact p.window_cover

theorem Fits.region {u : Option Planar.Patch} {ha : IsVanishingMesh a} (h : Fits u ha U) :
    ∀ᶠ n in atTop, regionSites ha (bounded_window u) n ⊆ U n := by
  cases u with
  | none =>
    refine .of_forall fun n i hi => False.elim ?_
    exact (mem_regionSites ha (bounded_window none) n i).mp hi
  | some w => exact h w rfl

theorem fits_of_disjoint {S V : ℕ → Finset PlaneSite} {A : Set ℂ}
    (ha : IsVanishingMesh a) (hv : Germ.Exhausts a V) (hs : Germ.Within a S A)
    (hu : Disjoint (window u) A) : Fits u ha (fun n => V n \ S n) := by
  rintro w rfl
  exact hs.exterior ha hv w hu

end Side

namespace Germ

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {P₀ : ℕ → Pair} {f g : TemperedField → ℝ}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    (b : ∀ n, Buffer (P₀ n)) (hV : Exhausts a (fun n => (b n).volume))

theorem actual_multiply_side (u v : Option Planar.Patch)
    (hu : Side.Fits u r.limit.1 (fun n => (b n).volume \ (P₀ n).first))
    (hv : Side.Fits v r.limit.1 (fun n => (b n).volume \ (P₀ n).second))
    (hf : Measurable[Coupling.localGerm (Side.window u)] f)
    (hg : Measurable[Coupling.localGerm (Side.window v)] g)
    (hfb : ∀ᵐ x ∂μ.toMeasure, |f x| ≤ 1) (hgb : ∀ᵐ x ∂μ.toMeasure, |g x| ≤ 1)
    {y : Plane μ →L[ℝ] Plane μ}
    (hy : ∀ x, (actual r b hV).embed (y x) =ᵐ[(Coupling.law μ).prod (Coupling.law μ)]
      fun z => (f z.1.1 * g z.2.1) * (actual r b hV).embed x z) :
    ∃ Y, (actual r b hV).Approximates Y y :=
  actual_multiply_of r b hV
    (limit_of_spin r (germ_regionSites r (Side.bounded_window u) (Side.cover_window u)))
    (limit_of_spin r (germ_regionSites r (Side.bounded_window v) (Side.cover_window v)))
    hu.region hv.region hf hg hfb hgb hy

end Germ
end UniqueCFT.StripWindow
end
