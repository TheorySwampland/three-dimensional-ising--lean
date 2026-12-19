module

public import StressTensor.IsingIII.WardCharge.Basic
import StressTensor.Charge.Window.Strain
import StressTensor.Charge.Response
import StressTensor.Ward.Test

/-! A local dilation is the sum of a scalar strain and a separated
matrix test. The scalar strain disappears in the lattice pairing before
we invoke agreement with the separated kernel. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

open DilationCharge

variable {χ : RealTest} {p u : Point 2} {c : ℝ}
    {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {T : StressInsertion} {m : ℕ}

def velocity (χ : RealTest) (p : Point 2) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (i : Fin 3) : RealTest :=
  let g := fun x : Point 2 => (x i - p i) * χ x
  have hgc : HasCompactSupport g := hc.mul_left
  have hgs : ContDiff ℝ ∞ g := ((contDiff_apply ℝ _ i).sub contDiff_const).mul χ.smooth'
  hgc.toSchwartzMap hgs

theorem velocity_apply (hc : HasCompactSupport (χ : Point 2 → ℝ)) (p u : Point 2)
    (i : Fin 3) : velocity χ p hc i u = (u i - p i) * χ u := rfl

theorem velocity_compact (hc : HasCompactSupport (χ : Point 2 → ℝ)) (p : Point 2) :
    IsCompactFamily (velocity χ p hc) :=
  fun _ => hc.mul_left

theorem partial_velocity (hc : HasCompactSupport (χ : Point 2 → ℝ)) (p u : Point 2)
    (i j : Fin 3) :
    partialTest i (velocity χ p hc j) u =
      (u j - p j) * partialTest i χ u + χ u * ((Pi.single i 1 : Point 2) j) := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) j u).sub_const (p j)).fun_mul
    (χ.differentiable u).hasFDerivAt
  rw [Ward.partial_apply, Ward.partial_apply,
    show (velocity χ p hc j : Point 2 → ℝ) = (fun x => (x j - p j) * χ x) from rfl,
    hd.fderiv]
  rfl

theorem strain_velocity (hc : HasCompactSupport (χ : Point 2 → ℝ)) (p u : Point 2) :
    strain (velocity χ p hc) u = strainWindow χ p u + χ u • (1 : Tensor) := by
  ext i j
  simp only [strain, strainWindow, Matrix.of_apply, partial_velocity, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp only [Pi.single_eq_same, Matrix.one_apply_eq]
    ring
  simp only [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), Matrix.one_apply_ne h]
  ring

theorem strainWindow_test (hc : HasCompactSupport (χ : Point 2 → ℝ)) (p : Point 2) :
    IsTensorTest (strainWindow χ p) := by
  have ht := Charge.Window.subtract_scalar_test (Ward.strain_test (velocity_compact hc p))
    hc χ.smooth'
  simpa only [strain_velocity, add_sub_cancel_right] using ht

theorem strainWindow_continuous (hc : HasCompactSupport (χ : Point 2 → ℝ)) (p : Point 2) :
    Continuous (strainWindow χ p) :=
  continuous_pi fun i => continuous_pi fun j => ((strainWindow_test hc p).2.2 i j).continuous

private theorem partial_local (h : (χ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => c) (i : Fin 3) :
    partialTest i χ u = 0 := by
  rw [Ward.partial_apply, h.fderiv_eq]
  simp

theorem outside_window (p : Point 2) (h : (χ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => c) :
    u ∉ tsupport (strainWindow χ p) := by
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [h.eventuallyEq_nhds] with x hx
  ext i j
  simp [strainWindow, partial_local hx]

theorem divergence_local (hc : HasCompactSupport (χ : Point 2 → ℝ)) (p : Point 2)
    (h : (χ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => c) :
    divergence (velocity χ p hc) u = 3 * c := by
  rw [divergence, sum_apply]
  simp [partial_velocity, partial_local h, h.eq_of_nhds]

/-- Removing the scalar term does not presuppose linearity of the smeared
functional at overlapping supports. -/
theorem smeared_window (hl : HasSmearedLimit ν z ℓ T)
    {f : Fin m → RealTest} (hf : IsCompactFamily f)
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) (p : Point 2) :
    T.smeared m (strainWindow χ p) f = T.smeared m (strain (velocity χ p hc)) f :=
  (Charge.discard_scalar hl hf (Ward.strain_test (velocity_compact hc p))
    (strainWindow_test hc p) (strain_velocity hc p)).symm

end StressTensor.IsingIII.WardCharge
end
