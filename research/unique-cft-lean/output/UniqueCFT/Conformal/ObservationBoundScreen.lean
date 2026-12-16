module

public import UniqueCFT.Conformal.ObservationBoundRangeBox
public import UniqueCFT.Conformal.ObservationBoundBoxLimit
public import UniqueCFT.Lattice.Observation.Localization
public import UniqueCFT.Observation.MaskLocalization

/-! Compare the full likelihood increment with the same likelihood
restricted to a window. The two masks act on a single spin sample and
the same pair of Gaussian vectors. Only the first masked input law
enters the screening estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open Overlap Gibbs
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped RealInnerProductSpace Classical

variable {S : Finset Site} {V : Submodule ℝ ProfileSpace}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A T U W : Set (Point 2)} (h : StableMask V T) (k : StableMask V U)
    (m : StableMask V W) (v u : ↥S → V) (w : ↥S → E) (L : V →L[ℝ] E)

/-- The random variable whose absolute first moment is the screening
budget. The two likelihood models share a common spin marginal. -/
def maskError (p : Pattern S → ℝ) (z : Pattern S × V × V) : ℝ :=
  let x := h.report (Signal.linear u value) z
  let y := k.report (Signal.linear u value) z
  (Real.log (Mixture.density p (Signal.linear v value) y) -
    Real.log (Mixture.density p (Signal.linear v value) x)) -
  (Real.log (Mixture.density p (Signal.linear w value) (L y)) -
    Real.log (Mixture.density p (Signal.linear w value) (L x)))

private theorem continuousAt_log_density (ν : CriticalState) (y : E) :
    ContinuousAt (fun p => Real.log (Mixture.density p (Signal.linear w value) y)) (mass ν S) := by
  have hc : Continuous (fun p => Mixture.density p (Signal.linear w value) y) := by
    unfold Mixture.density
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  exact hc.continuousAt.log
    (Mixture.density_pos _ _ (mass_nonneg ν S) (mass_sum ν S) y).ne'

theorem maskError_continuousAt (ν : CriticalState) (z : Pattern S × V × V) :
    ContinuousAt (fun p => maskError h k v u w L p z) (mass ν S) := by
  exact ((continuousAt_log_density v ν _).sub (continuousAt_log_density v ν _)).sub
    ((continuousAt_log_density w ν _).sub (continuousAt_log_density w ν _))

theorem density_boxArray {r : ℕ} (hS : S ⊆ box r) :
    Mixture.density (boxCylinderProbability criticalBeta r S) (Signal.linear w value) =
      Mixture.density (gridPrior (box r)) (inputSignal (boxArray (box r) w)) := by
  rw [boxCylinder_eq_pushMass hS, Mixture.density_pushMass]
  exact congrArg (Mixture.density _) (funext fun σ => (linear_boxArray_eq hS w σ).symm)

/-- A projection identity for every sensor remains true in any
larger free domain after extension by zero. -/
theorem inner_boxArray {D : Finset Site} (hL : ∀ i y, ⟪w i, L y⟫ = ⟪v i, m.select y 0⟫)
    (i : ↥D) (y : V) :
    ⟪boxArray D w i, L y⟫ = ⟪boxArray D v i, m.select y 0⟫ := by
  by_cases hi : i.val ∈ S
  · simp only [boxArray, extendDirection, hi, ↓reduceDIte, hL]
  · simp [boxArray, extendDirection, hi]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

theorem maskError_measurable (p : Pattern S → ℝ) : Measurable (maskError h k v u w L p) := by
  have hr (B : Set (Point 2)) (hB : StableMask V B) :
      Measurable (hB.report (Signal.linear u value)) :=
    (hB.measurePreserving_report (fun _ => 0) (Signal.linear u value) (by
      intro i
      exact le_rfl)).measurable
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hv := (Mixture.continuous_density p (Signal.linear v value)).measurable
  have hw := (Mixture.continuous_density p (Signal.linear w value)).measurable.comp L.continuous.measurable
  exact (((hv.comp (hr _ k)).log).sub (hv.comp (hr _ h)).log).sub
    (((hw.comp (hr _ k)).log).sub (hw.comp (hr _ h)).log)

theorem measurePreserving_boxInput {r : ℕ} (hS : S ⊆ box r) :
    MeasurePreserving (fun z : BoxConfig r × V × V =>
      h.report (Signal.linear u value) (boxPattern hS z.1, z.2))
      ((finiteLaw (gridPrior (box r))).prod ((stdGaussian V).prod (stdGaussian V)))
      (inputLaw (boxArray (box r) (h.signal u))) := by
  have hp := h.measurePreserving_report_of_noise (Signal.linear u value) (boxCylinder_nonneg hS)
    (measurePreserving_boxPattern hS) (MeasurePreserving.id ((stdGaussian V).prod (stdGaussian V)))
  rw [h.signal_linear, density_boxArray _ hS] at hp
  exact hp

end UniqueCFT.Observation.Spin
end
