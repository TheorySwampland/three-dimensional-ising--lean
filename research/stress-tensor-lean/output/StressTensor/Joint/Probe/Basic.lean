module

public import StressTensor.Joint.Fusion.Basic
public import StressTensor.Lower.Vector
public import NonzeroQFT.HankelBump

/-! The normalized positive probes may have unrelated profiles and shrink
at unrelated rates. Only support containment is required on each tail. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Radial (Ambient localSpace outsideAt)
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology RealInnerProductSpace

def Pinches (x : Point 2) (f : ℕ → RealTest) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, IsUnitBumpAt (f n) x δ

def PairTest {μ : FieldLaw} {Δ : ℝ} (hm : Lower.Magnetic μ Δ)
    (D : ShellData μ) (τ : ℝ) : Prop :=
  ∀ (x e : Point 2) (r : ℝ), 0 < r → radius e = 1 →
    ∀ G ∈ localSpace μ (outsideAt x (2 * r)), ∀ (f g : ℕ → RealTest),
      Pinches (x + r • e) f → Pinches (x - r • e) g →
        Tendsto (fun n => ⟪G, hm.vector (f n) (g n)⟫) atTop
          (𝓝 (τ ^ 2 * ⟪G, D.pairVector x e r⟫))

end StressTensor.Joint
end
