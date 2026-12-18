module

public import StressTensor.Unit.Cell

/-! The cubic identities required of a family of affine cells. Only
permutations of the positive coordinate axes enter the reconstruction
of symmetric traceless tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit.Cell

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)

structure Covariant (P : Tensor → Cell) : Prop where
  add : ∀ A B S, (P (A + B)).value S = (P A).value S + (P B).value S
  smul : ∀ (c : ℝ) A S, (P (c • A)).value S = c • (P A).value S
  perm : ∀ (a : Cube), (∀ i, a.reverse i = false) → ∀ A S σ,
    (P A).value S (σ ∘ a.site) =
      (P (Matrix.of fun i j => A (a.axis i) (a.axis j))).value S σ

end StressTensor.Unit.Cell
end
