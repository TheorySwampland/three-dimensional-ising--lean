module

public import UniqueCFT.Lattice.Signed.Sinh

/-!
# Magnetic outer-product approximations

The four coefficients are bounded before the precision is chosen. At
one scale pair the same row coefficient must serve both columns and
the same column coefficient must serve both rows.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Filter MeasureTheory IsingI.BoxHit QFTModel.Ising3D

def coshReading (ν : CriticalState) (p : NormalizationTest) (n : ℕ)
    (f : RealTest) (σ : SpinConfiguration) : ℝ :=
  Real.cosh (normalizedMagnetization ν p ((n:ℝ)⁻¹) σ f)

def sinhQuotient (ν : CriticalState) (p : NormalizationTest) (n m : ℕ)
    (f h : RealTest) : ℝ :=
  (∫ σ, sinhReading ν p n f σ * sinhReading ν p m h σ ∂ν.val.toMeasure) /
    (∫ σ, coshReading ν p n f σ * coshReading ν p m h σ ∂ν.val.toMeasure)

def SinhApproximation (ν : CriticalState) : Prop :=
  ∀ (p : NormalizationTest) (f g h k : RealTest),
    WindowTest 2 3 f → WindowTest 2 3 g → WindowTest (1/2) 1 h → WindowTest (1/2) 1 k →
    ∀ n m : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun j => (m j:ℝ) / n j) atTop atTop →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ A A' B B' : ℝ,
      |A| ≤ C ∧ |A'| ≤ C ∧ |B| ≤ C ∧ |B'| ≤ C ∧
      |spinCov ν (sinhReading ν p (n i) f) (sinhReading ν p (m i) h) /
        (Real.sqrt (density ν (m i)) / Real.sqrt (density ν (n i))) - A * B| ≤ ε ∧
      |spinCov ν (sinhReading ν p (n i) f) (sinhReading ν p (m i) k) /
        (Real.sqrt (density ν (m i)) / Real.sqrt (density ν (n i))) - A * B'| ≤ ε ∧
      |spinCov ν (sinhReading ν p (n i) g) (sinhReading ν p (m i) h) /
        (Real.sqrt (density ν (m i)) / Real.sqrt (density ν (n i))) - A' * B| ≤ ε ∧
      |spinCov ν (sinhReading ν p (n i) g) (sinhReading ν p (m i) k) /
        (Real.sqrt (density ν (m i)) / Real.sqrt (density ν (n i))) - A' * B'| ≤ ε

def SinhQuotientApproximation (ν : CriticalState) : Prop :=
  ∀ (p : NormalizationTest) (f g h k : RealTest),
    WindowTest 2 3 f → WindowTest 2 3 g → WindowTest (1/2) 1 h → WindowTest (1/2) 1 k →
    ∀ n m : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun j => (m j:ℝ) / n j) atTop atTop →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ A A' B B' : ℝ,
      |A| ≤ C ∧ |A'| ≤ C ∧ |B| ≤ C ∧ |B'| ≤ C ∧
      |sinhQuotient ν p (n i) (m i) f h /
        (Real.sqrt (density ν (m i)) / Real.sqrt (density ν (n i))) - A * B| ≤ ε ∧
      |sinhQuotient ν p (n i) (m i) f k /
        (Real.sqrt (density ν (m i)) / Real.sqrt (density ν (n i))) - A * B'| ≤ ε ∧
      |sinhQuotient ν p (n i) (m i) g h /
        (Real.sqrt (density ν (m i)) / Real.sqrt (density ν (n i))) - A' * B| ≤ ε ∧
      |sinhQuotient ν p (n i) (m i) g k /
        (Real.sqrt (density ν (m i)) / Real.sqrt (density ν (n i))) - A' * B'| ≤ ε

end UniqueCFT.Mixing
end
