module

public import StressTensor.Primary.Frame.Rotation

/-! Local scalar identities on an open set of exterior configurations.
They are stated only for complex numbers, before construction of the
candidate tensor on the magnetic sphere. The permitted angles can
depend on the configuration. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter UniqueCFT.Radial QFTInfra.Foundation
open scoped Topology

abbrev Observation := ∀ {n : ℕ}, Fin 3 → Fin 3 → Config 2 n → ℂ

structure ScalarLaw (A : ∀ n : ℕ, Set (Config 2 n)) (F : Observation) : Prop where
  symmetric : ∀ n, ∀ Y ∈ A n, ∀ i j, F i j Y = F j i Y
  trace : ∀ n, ∀ Y ∈ A n, (∑ i, F i i Y) = 0
  rotate : ∀ n, ∀ Y ∈ A n, ∀ i j : Fin 3, i < j →
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ k l, F k l Y = ∑ r, ∑ s,
      ((Primary.Frame.rotation i j t r k * Primary.Frame.rotation i j t s l : ℝ) : ℂ) *
        F r s (fun b => planeTurn i j t (Y b))
  divergence : ∀ n, ∀ Y ∈ A n, ∀ j,
    (∑ i, deriv (fun t : ℝ => F i j (fun b => Y b - t • axis i)) 0) = 0

end StressTensor.IsingIII.RadialSpin.Intrinsic
