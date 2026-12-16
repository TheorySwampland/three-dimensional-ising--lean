module

public import UniqueCFT.Lattice.Signed.Sinh
public import UniqueCFT.Lattice.Signed.Small

/-!
# The bounded two-scale determinant

An inner ball and an outer shell suffice. Both tests on each side are
allowed to depend on the two integer scales.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Filter IsingI.BoxHit QFTModel.Ising3D

def BoundedShell (ν : CriticalState) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n m : ℕ → ℕ, Tendsto n atTop atTop →
    Tendsto (fun j => (m j:ℝ) / n j) atTop atTop →
    ∀ᶠ j in atTop, ∀ F G H J : SpinConfiguration → ℝ,
      SpinLocal (box (n j)) F → SpinLocal (box (n j)) G →
      SpinLocal (box (3*m j) \ box (2*m j)) H → SpinLocal (box (3*m j) \ box (2*m j)) J →
      (∀ σ, |F σ| ≤ 1) → (∀ σ, |G σ| ≤ 1) → (∀ σ, |H σ| ≤ 1) → (∀ σ, |J σ| ≤ 1) →
      |spinDet ν F G H J| ≤ ε * (density ν (m j) / density ν (n j))

end UniqueCFT.Mixing
end
