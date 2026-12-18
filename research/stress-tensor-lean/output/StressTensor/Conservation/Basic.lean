module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated

/-! Interfaces for passing from the two-point divergence identity to the
conservation law at an arbitrary insertion of a mixed kernel. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- The divergence in a distinguished first slot, keeping all remaining
positions and polarizations fixed. -/
def headDivergence (K : MixedKernel) {k m : ℕ} (x : Point 2) (p : Config 2 k)
    (q : Config 2 m) (A : Fin k → Tensor) (b : Fin 3) : ℝ :=
  ∑ d : Fin 3, fderiv ℝ
    (fun u : Point 2 => K (k + 1) m (Fin.cons u p) q
      (Fin.cons (Matrix.single d b 1) A)) x (Pi.single d 1)

/-- Transversality of the stress two-point function in the first variable. -/
def IsTTTransverse (K : MixedKernel) : Prop :=
  ∀ (x y : Point 2), x ≠ y → ∀ (B : Tensor) (b : Fin 3),
    (∑ d : Fin 3, fderiv ℝ (fun u : Point 2 =>
      K 2 0 ![u,y] Fin.elim0 ![Matrix.single d b 1,B]) x (Pi.single d 1)) = 0

/-- The special configuration in which the time-zero plane separates
the differentiated point from all other insertions. -/
def IsPlaneConserved (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (x : Point 2) (p : Config 2 k) (q : Config 2 m),
    IsSeparated (Fin.cons x p) q → x 0 < 0 → (∀ i, 0 < p i 0) → (∀ j, 0 < q j 0) →
      ∀ (A : Fin k → Tensor) (b : Fin 3), headDivergence K x p q A b = 0

/-- Conservation in the first slot on all separated configurations. -/
def IsHeadConserved (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (x : Point 2) (p : Config 2 k) (q : Config 2 m),
    IsSeparated (Fin.cons x p) q →
      ∀ (A : Fin k → Tensor) (b : Fin 3), headDivergence K x p q A b = 0

end StressTensor.Conservation
end
