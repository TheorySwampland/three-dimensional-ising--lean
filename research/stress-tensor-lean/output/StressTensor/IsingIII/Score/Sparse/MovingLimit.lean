module

public import StressTensor.IsingIII.Score.Sparse.Moving
import StressTensor.IsingIII.Moving.Main
import StressTensor.Sampling

/-! Exact agreement on the full mesh transfers the calibrated moving
limit to the same sparse template at every separated configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {r : ℝ → ℕ} {W : Weight}

open QFTInfra.WightmanAxiom (WightmanFamily)

/-- Arbitrary representatives converging to a separated configuration
recover the kernel of the given realization. -/
theorem Matches.tendsto (h : Matches ν ℓ r W) (hr : IsLocalWeight r W)
    {z : ℝ → NormalizationFactor} {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    (hmag : IsMagneticCFTLimit ν z μ R Δ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2)
    {T : StressInsertion} {C : ℝ} (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (x : Config 2 k) (y : Config 2 m) (hs : IsSeparated x y)
    (A : Fin k → Tensor) (p : ℝ → Fin k → Site) (q : ℝ → Fin m → Site)
    (hp : ∀ i, Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (x i)))
    (hq : ∀ j, Tendsto (fun a => latticePoint a (q a j)) (𝓝[>] 0) (𝓝 (y j))) :
    Tendsto (fun a => weightedMoment ν z ℓ W a (p a) (q a) A) (𝓝[>] 0)
      (𝓝 (T.kernel k m x y A)) := by
  have ht := MovingSite.tendsto_moving_moment ν z μ R Δ hmag ℓ hD hF T C hC hT
    x y hs A p q hp hq
  refine ht.congr' ?_
  filter_upwards [h.moving hr z (m := m) (separated_iff.mp hs).1 hp] with a ha
  exact (ha (q a) A).symm

end StressTensor.IsingIII.Score.Sparse
end
