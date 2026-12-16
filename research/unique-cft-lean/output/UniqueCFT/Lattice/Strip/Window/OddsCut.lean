module

public import UniqueCFT.Lattice.Strip.Window.OddsLimit
public import UniqueCFT.Lattice.Strip.Window.Cuts

/-! Geometry for the four-kernel prediction formula, separated from
the probabilistic hypothesis that the kernels converge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

/-- A fixed rectifiable curve serves every deleted strip. The lattice
separator may depend both on the chosen strip and on the mesh. -/
def GeometricCuts (a : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (S E F : ℕ → Finset PlaneSite) : Prop :=
  ∃ (D : ℝ) (γ : ℝ → ℂ) (u v : ℝ), 0 < D ∧ BoundedVariationOn γ (Set.Icc u v) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ D → ∃ L R B : ℕ → Finset PlaneSite,
      Nonempty (UniqueCFT.Transfer.CubicSeparation (lifted (fun n => S n ∪ L n))
        (lifted (fun n => R n ∪ F n))) ∧ ∀ᶠ n in atTop,
        E n = (L n ∪ R n) ∪ B n ∧
        (∀ i ∈ B n, InTube γ u v δ (a n • Sweep.position (ω n) i)) ∧
        ∀ i ∈ B n, ∀ j ∈ S n, D ≤ a n * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)

end UniqueCFT.StripWindow.Likelihood
end
