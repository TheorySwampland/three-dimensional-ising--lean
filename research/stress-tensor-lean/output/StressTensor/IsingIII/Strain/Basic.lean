module

public import StressTensor.Ward.Test
public import StressTensor.Lower.Derivative

/-! The variation of the magnetic two-point kernel divided by its
value, and the directional strain measured by a shrinking pair. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Strain

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

def velocity (v : Fin 3 → RealTest) (x : Point 2) : Point 2 := fun i => v i x

/-- The traceless directional derivative along a unit vector. -/
def slope (v : Fin 3 → RealTest) (x e : Point 2) : ℝ :=
  (fderiv ℝ (velocity v) x e) ⬝ᵥ e - divergence v x / 3

/-- The two separated contacts are retained in the normalized variation. -/
def rate (Δ : ℝ) (v : Fin 3 → RealTest) (x y : Point 2) : ℝ :=
  (-2 * Δ) * (((velocity v x - velocity v y) ⬝ᵥ (x - y)) / radius (x - y) ^ 2) +
    (Δ / 3) * (divergence v x + divergence v y)

end StressTensor.IsingIII.Strain
end
