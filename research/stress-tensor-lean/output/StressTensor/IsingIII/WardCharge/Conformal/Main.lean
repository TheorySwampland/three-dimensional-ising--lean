module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Definition
public import StressTensor.IsingIII.WardCharge.Conformal.Action
import StressTensor.IsingIII.WardCharge.Conformal.Head
import StressTensor.IsingIII.WardCharge.Conformal.Induction
import StressTensor.IsingIII.WardCharge.Mixed

/-! The separated conformal Ward identity of the given stress realization.
Each insertion can carry its own constant cutoff value. Marking one point
gives the two local charges, with the frame action in the stress case. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge.Conformal

open QFTInfra.Foundation MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge

/-- The same realization gives the arbitrary-window law and the
integrability needed to form its charge. -/
theorem ward_of_stress {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} {x : Config 2 k} {y : Config 2 m} (hs : IsSeparated x y)
    (A : Fin k → Tensor) (g : Generator) {χ : RealTest}
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) (hx : ConstantNear χ x) (hy : ConstantNear χ y) :
    Integrable (integrand T.kernel x y A g χ) volume ∧
      charge T.kernel x y A g χ = localAction Δ T.kernel x y A g χ := by
  obtain ⟨c,hc',hU⟩ := calibrated_pair h hℓ hC hT
  exact ⟨integrand_integrable hT.smooth (window_test g hc) (separated_window hs hx hy g) A,
    local_ward hT hU hc' k x y hs A g χ hc hx hy⟩

end StressTensor.IsingIII.WardCharge.Conformal

namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge

open QFTInfra.Foundation MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.WardCharge (constantNear_zero)
open StressTensor.IsingIII.WardCharge.Conformal

/-- The local magnetic charge implements the positional derivative and
the magnetic scaling weight in the prescribed mixed background. -/
theorem magnetic_conformal_charge (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (p : Point 2) (x : Config 2 k) (y : Config 2 m)
    (hs : IsSeparated x (Fin.cons p y)) (A : Fin k → Tensor)
    (g : Generator) (χ : RealTest) (hχ : DilationCharge.IsCutoff χ p x y) :
    Integrable (integrand T.kernel x (Fin.cons p y) A g χ) volume ∧
    (∫ u, integrand T.kernel x (Fin.cons p y) A g χ u) =
      fderiv ℝ (fun t : Point 2 => T.kernel k (m + 1) x (Fin.cons t y) A) p (velocity g p) +
      Δ * dilation g p * T.kernel k (m + 1) x (Fin.cons p y) A := by
  obtain ⟨hi,hw⟩ := ward_of_stress h ⟨hD,hF⟩ hC hT hs A g hχ.1
    (constantNear_zero hχ.2.2.1) ((constantNear_zero hχ.2.2.2).cons hχ.2.1)
  exact ⟨hi, hw.trans (magnetic_head hT.smooth hs hχ Δ A g)⟩

/-- The stress charge also acts on the two indices of the marked
polarization by the infinitesimal orthogonal frame. -/
theorem stress_conformal_charge (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (p : Point 2) (x : Config 2 k) (y : Config 2 m)
    (hs : IsSeparated (Fin.cons p x) y) (A : Fin k → Tensor) (B : Tensor)
    (g : Generator) (χ : RealTest) (hχ : DilationCharge.IsCutoff χ p x y) :
    Integrable (integrand T.kernel (Fin.cons p x) y (Fin.cons B A) g χ) volume ∧
    (∫ u, integrand T.kernel (Fin.cons p x) y (Fin.cons B A) g χ u) =
      fderiv ℝ (fun t : Point 2 =>
        T.kernel (k + 1) m (Fin.cons t x) y (Fin.cons B A)) p (velocity g p) +
      3 * dilation g p * T.kernel (k + 1) m (Fin.cons p x) y (Fin.cons B A) +
      T.kernel (k + 1) m (Fin.cons p x) y
        (Fin.cons (rotation g p * B - B * rotation g p) A) := by
  obtain ⟨hi,hw⟩ := ward_of_stress h ⟨hD,hF⟩ hC hT hs (Fin.cons B A) g hχ.1
    ((constantNear_zero hχ.2.2.1).cons hχ.2.1) (constantNear_zero hχ.2.2.2)
  exact ⟨hi, hw.trans (stress_head hT.smooth hs hχ Δ A B g)⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge
