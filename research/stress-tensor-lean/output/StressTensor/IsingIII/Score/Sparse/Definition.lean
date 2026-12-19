module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition

/-! A variable local scalar weight on the original spins. The polynomial
degree is fixed before the mesh threshold. The number of stress slots
and the magnetic sites may then be arbitrary, subject only to separation
of the stress neighborhoods. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

/-- Signed coordinate permutation, with one selected input per output. -/
def signedSite (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (x : Site) : Site :=
  fun i => if ε i then -(x (π i)) else x (π i)

abbrev Weight := ℝ → SpinConfiguration → Site → ℝ

/-- A nonnegative weight with a vanishing physical range. -/
structure IsLocalWeight (r : ℝ → ℕ) (W : Weight) : Prop where
  range : Tendsto (fun a => a * (r a : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0)
  positive : ∀ a, 0 < a → 1 ≤ r a
  nonneg : ∀ a σ x, 0 ≤ W a σ x
  continuous : ∀ a x, Continuous (fun σ => W a σ x)
  local_eq : ∀ a x σ τ, (∀ y ∈ box (r a), σ (y + x) = τ (y + x)) → W a σ x = W a τ x
  translate : ∀ a σ x y, W a (fun u => σ (u + y)) x = W a σ (x + y)
  even : ∀ a σ x, W a (fun u => !(σ u)) x = W a σ x
  cubic : ∀ a π ε σ x, W a (σ ∘ signedSite π ε) x = W a σ (signedSite π ε x)

/-- The tensor function has no auxiliary source of randomness. -/
def template (ℓ : ℝ × ℝ) (W : Weight) (a : ℝ) (σ : SpinConfiguration) (x : Site) : Tensor :=
  W a σ x • latticeTensor ℓ σ x

/-- Any finite linear combination of spin monomials of degree at most m.
Repetitions and collisions with stress neighborhoods are allowed. -/
def spinPolynomials (m : ℕ) : Submodule ℝ (SpinConfiguration → ℝ) :=
  Submodule.span ℝ {P | ∃ n ≤ m, ∃ q : Fin n → Site, P = fun σ => ∏ j, spinValue σ (q j)}

/-- The cubes of radius r about distinct stress insertions do not overlap. -/
def Apart {k : ℕ} (r : ℕ) (p : Fin k → Site) : Prop :=
  ∀ i j, i ≠ j → ∃ d, 2 * (r : ℤ) < |p i d - p j d|

/-- Exact equality, before passing to a limit, for all sufficiently fine
meshes at each fixed magnetic degree. -/
def Matches (ν : CriticalState) (ℓ : ℝ × ℝ) (r : ℝ → ℕ) (W : Weight) : Prop :=
  ∀ m : ℕ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ k : ℕ, ∀ p : Fin k → Site, Apart (r a) p →
    ∀ (A : Fin k → Tensor) (P : SpinConfiguration → ℝ), P ∈ spinPolynomials m →
      (∫ σ, (∏ i, contract (A i) (template ℓ W a σ (p i))) * P σ ∂ν.val.toMeasure) =
        ∫ σ, (∏ i, contract (A i) (latticeTensor ℓ σ (p i))) * P σ ∂ν.val.toMeasure

/-- Compact testing of the weighted stress using exactly the original mesh. -/
def tested (ℓ : ℝ × ℝ) (W : Weight) (H : Point 2 → Tensor) (a : ℝ) (σ : SpinConfiguration) : ℝ :=
  ∑' x : Site, contract (template ℓ W a σ x) (H (latticePoint a x))

/-- The tested sum is exactly zero with probability tending to one. -/
def Vanishes (ν : CriticalState) (ℓ : ℝ × ℝ) (W : Weight) : Prop :=
  ∀ H : Point 2 → Tensor, HasCompactSupport H →
    Tendsto (fun a => ν.val.toMeasure.real {σ | tested ℓ W H a σ ≠ 0})
      (𝓝[>] (0 : ℝ)) (𝓝 0)

end StressTensor.IsingIII.Score.Sparse
end
