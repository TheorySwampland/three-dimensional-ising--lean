module

public import OSReconstruction.SCV.PaleyWienerSchwartz
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Hilbert-valued evaluation of the Fourier–Laplace kernel.
The same Schwartz test works for every scalar matrix element. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open MeasureTheory
open scoped ComplexInnerProductSpace

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Set (Fin m → ℝ)) (ho : IsOpen C) (hv : Convex ℝ C) (hc : IsCone C)
    (hs : IsSalientCone C) (T : SchwartzMap (Fin m → ℝ) ℂ →L[ℂ] H)

/-- The Fourier–Laplace vector of a Hilbert-valued spectral distribution.
As for the scalar kernel, the value is zero off the tube. -/
def value (z : Fin m → ℂ) : H :=
  T (multiDimPsiZExt C ho hv hc hs z)

theorem value_continuousOn : ContinuousOn (value C ho hv hc hs T) (SCV.TubeDomain C) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact T.continuous.comp (continuous_multiDimPsiZExt_comp_of_mem_tube
    C ho hv hc hs Subtype.val continuous_subtypeVal (fun z => z.property))

theorem inner_value (u : H) (z : Fin m → ℂ) :
    ⟪u, value C ho hv hc hs T z⟫ =
      fourierLaplaceExtMultiDim C ho hv hc hs ((innerSL ℂ u).comp T) z := by
  rw [fourierLaplaceExtMultiDim_eq_ext]
  rfl

theorem inner_value_differentiableOn
    (hT : ∀ u : H, HasFourierSupportInDualCone C ((innerSL ℂ u).comp T)) (u : H) :
    DifferentiableOn ℂ (fun z => ⟪u, value C ho hv hc hs T z⟫) (SCV.TubeDomain C) := by
  simp only [inner_value]
  exact fourierLaplaceExtMultiDim_holomorphic C ho hv hc hs _ (hT u)

/-- A compactly supported smear on a positive horizontal slice is a Bochner integral. -/
theorem value_integrable (η : Fin m → ℝ) (hη : η ∈ C)
    (f : SchwartzMap (Fin m → ℝ) ℂ) (hf : HasCompactSupport (⇑f))
    (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x : Fin m → ℝ => f x • value C ho hv hc hs T
      (fun i => (x i : ℂ) + (ε : ℂ) * (η i : ℂ) * Complex.I)) := by
  let z := fun (x : Fin m → ℝ) i => (x i : ℂ) + (ε : ℂ) * (η i : ℂ) * Complex.I
  have hcont : Continuous (fun x => value C ho hv hc hs T (z x)) :=
    (value_continuousOn C ho hv hc hs T).comp_continuous (by unfold z; fun_prop)
      (fun x => realPlusIEpsEta_mem_tubeDomain C hc x η hη ε hε)
  exact (f.continuous.smul hcont).integrable_of_hasCompactSupport
    (hf.smul_right (f' := fun x => value C ho hv hc hs T (z x)))

end StressTensor.IsingIII.OPE.Buffered.Tube
