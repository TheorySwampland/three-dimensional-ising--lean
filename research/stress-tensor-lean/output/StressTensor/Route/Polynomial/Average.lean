module

public import StressTensor.Route.Polynomial.Character
import UniqueCFT.Lattice.Even.Cell
import UniqueCFT.Lattice.Even.WickLimit

/-! Common-orbit insertions at a fixed mesh. A finite cover of the
physical window suffices to prove dependence on finitely many squared
channels, even when the sampled physical points vary continuously. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Sampling

variable {k : ℕ} {a : ℝ}

def orbitAverage (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (R : ℝ) (d : Fin k → Fin 4) (W : Config 2 k → ℝ) (σ : SpinConfiguration) : ℝ :=
  ∫ x, W x * (∏ i, orbitReading (d i) (P.site (x i)) σ / normalization ν p a ^ 2)
    ∂configurationVolume R k

theorem orbitAverage_squares_ae (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (R : ℝ) (d : Fin k → Fin 4) (W : Config 2 k → ℝ) (ha : 0 < a)
    (hw : ∀ᵐ x ∂configurationVolume R k, W x ≠ 0 → ∀ i, coordinate.accept (P.site (x i))) :
    ReadsSquares coordinate (orbitAverage ν p P R d W) := by
  obtain ⟨S, hs⟩ := P.exists_cover ha R
  refine ⟨S, fun σ τ h => integral_congr_ae ?_⟩
  filter_upwards [ae_configuration R k, hw] with x hx ht
  by_cases hW : W x = 0
  · simp only [hW, zero_mul]
  apply congrArg (W x * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [orbitReading_eq, orbitReading_eq]
  simp only [h _ (hs _ (hx.2 i)) (ht hW i)]

theorem orbitAverage_squares (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (R : ℝ) (d : Fin k → Fin 4) (W : Config 2 k → ℝ) (ha : 0 < a)
    (hw : ∀ x, W x ≠ 0 → ∀ i, coordinate.accept (P.site (x i))) :
    ReadsSquares coordinate (orbitAverage ν p P R d W) :=
  orbitAverage_squares_ae ν p P R d W ha (.of_forall hw)

end StressTensor.Route
end
