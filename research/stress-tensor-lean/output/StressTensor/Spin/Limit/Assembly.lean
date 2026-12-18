module

public import StressTensor.Spin.Limit.Kernel
public import StressTensor.Moving

/-! Complete a family of positive-stress kernels by the magnetic witness.
The assigned kernels at positive stress arity are definitionally unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.Spin

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {ℓ : ℝ × ℝ} {K : CorrelationKernel} {L : MixedKernel} {Δ : ℝ}

def withMagnetic (K : CorrelationKernel) (L : MixedKernel) : MixedKernel
  | 0, m, _, y => MultilinearMap.constOfIsEmpty _ _ (K m y)
  | k + 1, m, x, y => L (k + 1) m x y

@[simp] theorem magnetic_withMagnetic (K : CorrelationKernel) (L : MixedKernel) :
    magneticKernel (withMagnetic K L) = K := rfl

@[simp] theorem withMagnetic_succ (K : CorrelationKernel) (L : MixedKernel)
    (k m : ℕ) (x : Config 2 (k + 1)) (y : Config 2 m) :
    withMagnetic K L (k + 1) m x y = L (k + 1) m x y := rfl

/-- The smoothness obligation at zero stress is automatic. -/
theorem withMagnetic_smooth (hK : RepresentsSeparatedMoments μ K)
    (hL : ∀ (k m : ℕ) (A : Fin (k + 1) → Tensor),
      ContDiffOn ℝ ∞ (fun p : Config 2 (k + 1) × Config 2 m => L (k + 1) m p.1 p.2 A)
        {p | IsSeparated p.1 p.2}) :
    IsSmoothOffDiagonal (withMagnetic K L) := by
  intro k m A
  cases k with
  | succ n => exact hL n m A
  | zero =>
    obtain ⟨_, _, hs⟩ := hK
    exact (hs m).1.comp contDiff_snd.contDiffOn (fun _ h => (separated_iff.mp h).2.1)

/-- The primary transformation at zero stress is precisely the magnetic law. -/
theorem withMagnetic_primary (hK : IsConformallyCovariant Δ K)
    (hL : ∀ (k m : ℕ) (x : Config 2 (k + 1)) (y : Config 2 m), IsSeparated x y →
      ∀ A : Fin (k + 1) → Tensor,
      (∀ (Q : Tensor) (v : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
        L (k + 1) m (fun i => r • Q.mulVec (x i) + v) (fun j => r • Q.mulVec (y j) + v)
            (fun i => transform Q (A i)) =
          r ^ (-(3 * ((k + 1 : ℕ) : ℝ) + (m : ℝ) * Δ)) * L (k + 1) m x y A) ∧
      ((∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) →
        L (k + 1) m (fun i => (radius (x i) ^ 2)⁻¹ • x i)
            (fun j => (radius (y j) ^ 2)⁻¹ • y j)
            (fun i => transform (inversionMatrix (x i)) (A i)) =
          (∏ i, radius (x i) ^ 6) * (∏ j, radius (y j) ^ (2 * Δ)) * L (k + 1) m x y A)) :
    IsPrimary Δ (withMagnetic K L) := by
  intro k m x y hs A
  cases k with
  | succ n => exact hL n m x y hs A
  | zero =>
    obtain ⟨hQ, hi⟩ := hK m y (separated_iff.mp hs).2.1
    constructor
    · intro Q v r horth hr
      rw [Nat.cast_zero, mul_zero, zero_add, ← neg_mul]
      exact hQ Q v r horth hr
    · intro _ hy
      rw [Fin.prod_univ_zero, one_mul]
      exact hi hy

/-- Only moving limits with a positive number of stresses remain. -/
theorem withMagnetic_moving
    (h0 : ∀ (m : ℕ) (y : Config 2 m), Function.Injective y → ∀ q : ℝ → Fin m → Site,
      (∀ i, Tendsto (fun a => latticePoint a (q a i)) (𝓝[>] 0) (𝓝 (y i))) →
      Tendsto (fun a => latticeMoment ν z ℓ a Fin.elim0 (q a) Fin.elim0)
        (𝓝[>] 0) (𝓝 (K m y)))
    (hL : ∀ (k m : ℕ) (x : Config 2 (k + 1)) (y : Config 2 m), IsSeparated x y →
      ∀ (A : Fin (k + 1) → Tensor) (p : ℝ → Fin (k + 1) → Site) (q : ℝ → Fin m → Site),
        (∀ i, Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (x i))) →
        (∀ j, Tendsto (fun a => latticePoint a (q a j)) (𝓝[>] 0) (𝓝 (y j))) →
        Tendsto (fun a => latticeMoment ν z ℓ a (p a) (q a) A)
          (𝓝[>] 0) (𝓝 (L (k + 1) m x y A))) :
    MovingLimit ν z ℓ (withMagnetic K L) := by
  intro k m x y hs A p q hp hq
  cases k with
  | succ n => exact hL n m x y hs A p q hp hq
  | zero =>
    have he : p = fun _ => Fin.elim0 := Subsingleton.elim _ _
    have ha : A = Fin.elim0 := Subsingleton.elim _ _
    rw [he, ha]
    exact h0 m y (separated_iff.mp hs).2.1 q hq

end StressTensor.Spin
end
