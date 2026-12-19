module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge.Definition
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair.Definition
public import StressTensor.Primary.Basic

/-! Local dilation integrals and magnetic pairs at full separation.
The dilation center and the center of a fusing pair may be different. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

open DilationCharge MagneticPair

variable {k m : ℕ}

def ends (y : Config 2 m) (q e : Point 2) (r : ℝ) : Config 2 (m + 2) :=
  Fin.cons (q + (r / 2) • e) (Fin.cons (q - (r / 2) • e) y)

def charge (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (χ : RealTest) (p : Point 2) : ℝ :=
  ∫ u, integrand K x y A χ p u

def chargePair (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (χ : RealTest) (p q e : Point 2) (r : ℝ) : ℝ :=
  r ^ (2 * Δ) * charge K x (ends y q e r) A χ p

/-- The compact version of the magnetic pair law. The polarization at
the integrated stress varies with its position on the window. -/
def UniformFusion (Δ : ℝ) (K : MixedKernel) (c : ℝ) : Prop :=
  ∀ {k m : ℕ} (p : Point 2) (S : Set (Config 2 k × Config 2 m × (Fin k → Tensor))),
    IsCompact S → (∀ q ∈ S, IsSeparated (Fin.cons p q.1) q.2.1) →
    ∀ e f : Point 2, radius e = 1 → radius f = 1 →
    TendstoUniformlyOn (fun r q =>
      (normalizedPair Δ K q.1 q.2.1 q.2.2 p e r -
        normalizedPair Δ K q.1 q.2.1 q.2.2 p f r) / r ^ 3)
      (fun q => c * K (k + 1) m (Fin.cons p q.1) q.2.1
        (Fin.cons (Primary.shear e f) q.2.2)) (𝓝[>] 0) S

theorem normalizedPair_eq (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (q e : Point 2) (r : ℝ) :
    normalizedPair Δ K x y A q e r = r ^ (2 * Δ) * K k (m + 2) x (ends y q e r) A := rfl

end StressTensor.IsingIII.WardCharge
end
