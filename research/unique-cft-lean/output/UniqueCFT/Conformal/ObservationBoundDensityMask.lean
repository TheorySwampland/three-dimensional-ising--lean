module

public import UniqueCFT.Conformal.ObservationBoundDensity
public import UniqueCFT.Conformal.ObservationBoundLayer
public import UniqueCFT.Observation.FiniteDifference.Mask

/-! Full-mask identities for the finite spatial report. Replacing noise
outside the observation cube preserves the tested likelihood exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open Sampling Tiling
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a Δ h : ℝ}
    {P : Grid a} {S : Finset Site} {V : Submodule ℝ ProfileSpace}
    {u : ↥S → V} {dose : Point 2 → ℝ} {A : Set (Point 2)} {N K : ℕ}

/-- Support is supplied by the dose, with no assumption about how the
lattice sampler treats points on a cell boundary. -/
theorem SignalVectors.support (hu : SignalVectors ν p P dose Δ h V.subtypeₗᵢ u)
    (hd : ∀ x, x ∉ A → dose x = 0) (z : ↥S) :
    ∀ᵐ x ∂volume, x ∉ A → (u z).val x = 0 := by
  filter_upwards [hu z] with x hx
  intro hn
  change (u z).val x = _ at hx
  rw [hx, siteProfile, hd x hn, zero_mul, mul_zero, zero_mul]

theorem SignalVectors.density_select (hu : SignalVectors ν p P dose Δ h V.subtypeₗᵢ u)
    (hm : StableMask V A) (hd : ∀ x, x ∉ A → dose x = 0) (y w : V) :
    Mixture.density (mass ν S) (Signal.linear u value) (hm.select y w) =
      Mixture.density (mass ν S) (Signal.linear u value) y :=
  hm.linear_density_select _ _ _ (hu.support hd) y w

/-- In particular the complete grid sees every nonzero signal vector. -/
theorem SignalVectors.density_select_layer
    (hu : SignalVectors ν p P (layerDose N K Δ) Δ h V.subtypeₗᵢ u)
    (hm : StableMask V (cube (2 ^ K))) (y w : V) :
    Mixture.density (mass ν S) (Signal.linear u value) (hm.select y w) =
      Mixture.density (mass ν S) (Signal.linear u value) y :=
  hu.density_select hm (fun _ hx => layerDose_zero N Δ hx) y w

/-- The full-mask equality required by limDensity_of_profiles. The
second noise can have any realization, including a coupled one. -/
theorem full_contrast_of_select {v : ↥S → V}
    (hu : SignalVectors ν p P (layerDose N K Δ) Δ h V.subtypeₗᵢ u)
    (hv : SignalVectors ν p P (layerDose N K Δ) Δ (-h) V.subtypeₗᵢ v)
    (hm : StableMask V (cube (2 ^ K)))
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {Y W : X → V} {F : X → ℝ}
    (hF : F =ᵐ[μ] fun x =>
      Real.log (Mixture.density (mass ν S) (Signal.linear u value) (hm.select (Y x) (W x))) -
      Real.log (Mixture.density (mass ν S) (Signal.linear v value) (hm.select (Y x) (W x)))) :
    F =ᵐ[μ] fun x =>
      Real.log (Mixture.density (mass ν S) (Signal.linear u value) (Y x)) -
      Real.log (Mixture.density (mass ν S) (Signal.linear v value) (Y x)) := by
  simpa only [hu.density_select_layer hm, hv.density_select_layer hm] using hF

/-- A compactly supported test is unchanged by the same switch. -/
theorem TestVector.inner_select {v : V} {r : ℝ} {f : RealTest}
    (hv : TestVector Δ r f V.subtypeₗᵢ v) (hm : StableMask V A)
    (hf : ∀ x, x ∉ A → f x = 0) (y w : V) :
    ⟪v, hm.select y w⟫ = ⟪v, y⟫ := by
  apply hm.inner_select _ y w
  filter_upwards [hv] with x hx
  intro hn
  change v.val x = _ at hx
  rw [hx, testProfile, hf x hn, mul_zero]

end UniqueCFT.Observation.Spin
end
