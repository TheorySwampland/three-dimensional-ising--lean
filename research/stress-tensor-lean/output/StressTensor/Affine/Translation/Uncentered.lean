module

public import StressTensor.Affine.Translation.Magnetic
public import StressTensor.Affine.Translation.Grid

/-! One deterministic mask before the priority average and before
centering. The empty family gives the expectation of the score. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open Contact (physicalBox)
open scoped Topology

variable {m : ℕ}

def rawPair (ν : CriticalState) (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (R h a : ℝ) (o : Site) (A : Active R h a o) (V : Ward.Variation) :=
  ∫ σ, ∫ w, score ν (physicalBox R a) (strength ν (width h a)) V.1 V.2
    (report (physicalBox R a) (strength ν (width h a)) (activeMask R h a o A) σ w) *
    Ward.observed (physicalBox R a) (strength ν (width h a)) (weights z a f) σ w
    ∂Ward.noise (physicalBox R a) ∂ν.val.toMeasure

def Uncentered (ν : CriticalState) (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (R h : ℝ) (U : ℝ → Site → Ward.Variation) (p : ℝ → ℝ) : Prop :=
  ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ (o : Offset (width h a))
    (j : Label (physicalBox R a) (width h a) o.val) (A : Active R h a o.val),
      |rawPair ν z f R h a o.val A (U a (center (physicalBox R a) (width h a) o.val j))| ≤ p a

def Small (ν : CriticalState) (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (R h : ℝ) (U : ℝ → Site → Ward.Variation) : Prop :=
  ∃ p, Tendsto p (𝓝[>] 0) (𝓝 0) ∧ Uncentered ν z f R h U p

end StressTensor.Affine.Translation
end
