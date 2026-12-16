module

public import UniqueCFT.Lattice.Strip.Window.OddsCut
public import UniqueCFT.Lattice.Transfer.Radial

/-! A fixed physical annulus for each positive-width cut. This records
the geometry needed by the transfer from the limiting magnetic field.
The integer separator may be constructed later on any finer mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

def RadialCuts (a : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (S E F : ℕ → Finset PlaneSite)
    (P : (ℕ → Finset PlaneSite) → Prop) : Prop :=
  ∃ (D : ℝ) (γ : ℝ → ℂ) (u v : ℝ), 0 < D ∧ BoundedVariationOn γ (Set.Icc u v) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ D → ∃ L R B : ℕ → Finset PlaneSite,
      Nonempty (UniqueCFT.Transfer.RadialGap a (lifted (fun n => S n ∪ L n))
        (lifted (fun n => R n ∪ F n))) ∧
      P (fun n => S n ∪ L n) ∧ P L ∧ P R ∧ P (fun n => R n ∪ F n) ∧ ∀ᶠ n in atTop,
        E n = (L n ∪ R n) ∪ B n ∧
        (∀ i ∈ B n, InTube γ u v δ (a n • Sweep.position (ω n) i)) ∧
        ∀ i ∈ B n, ∀ j ∈ S n, D ≤ a n * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)

end UniqueCFT.StripWindow.Likelihood
end
