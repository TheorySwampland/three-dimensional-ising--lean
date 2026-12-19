module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Basic
import StressTensor.Ward.Test
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Localize a conserved current by a smooth scalar. The current need
not be integrable at an insertion. The charge density vanishes near
each insertion where its scalar cutoff is constant. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {P : Set (Point 2)} {J : Current} {χ ψ : RealTest} {u : Point 2}

/-- The product rule for a real scalar times a complex current. -/
theorem div_smul (hJ : ContDiffAt ℝ 1 J u) (hd : divField J u = 0)
    {a : Point 2 → ℝ} (ha : DifferentiableAt ℝ a u) :
    divField (fun x => a x • J x) u =
      ∑ i : Fin 3, (fderiv ℝ a u (Pi.single i 1) : ℂ) * J u i := by
  have he (i : Fin 3) :
      fderiv ℝ (fun x => (a x • J x) i) u (Pi.single i 1) =
        a u • fderiv ℝ (fun x => J x i) u (Pi.single i 1) +
          (fderiv ℝ a u (Pi.single i 1) : ℂ) * J u i := by
    change fderiv ℝ (fun x => a x • J x i) u (Pi.single i 1) = _
    rw [fderiv_fun_smul ha ((contDiffAt_pi.mp hJ i).differentiableAt one_ne_zero)]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  unfold divField at hd ⊢
  simp only [he, Finset.sum_add_distrib, ← Finset.smul_sum, hd, smul_zero, zero_add]

theorem density_zero (J : Current) {c : ℝ}
    (h : (χ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => c) : density J χ u = 0 := by
  simp [density, Ward.partial_apply, h.fderiv_eq]

/-- The regularity required here is local to the complement of P. -/
theorem density_continuous (hJ : regular P J)
    (hc : ∀ p ∈ P, ∃ c : ℝ, (χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => c) :
    Continuous (density J χ) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ P
  · obtain ⟨c, h⟩ := hc x hx
    exact (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      (h.eventuallyEq_nhds.mono fun _ hx' => density_zero J hx')
  · unfold ContinuousAt density
    exact tendsto_finsetSum _ fun i _ =>
      ((Complex.continuous_ofReal.comp (partialTest i χ).continuous).tendsto x).mul
        (contDiffAt_pi.mp (hJ x hx).1 i).continuousAt

theorem density_integrable (hJ : regular P J) (hχ : HasCompactSupport ⇑χ)
    (hc : ∀ p ∈ P, ∃ c : ℝ, (χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => c) :
    Integrable (density J χ) volume := by
  refine (density_continuous hJ hc).integrable_of_hasCompactSupport (hχ.mono' ?_)
  intro x hx
  exact by_contra fun hn => hx (density_zero J (c := 0)
    (notMem_tsupport_iff_eventuallyEq.mp hn))

/-- A multiplier vanishing near the singularities gives a global test
current, independent of any value assigned to J at a singularity. -/
theorem localized_smooth (hJ : regular P J) {a : Point 2 → ℝ} (ha : ContDiff ℝ 1 a)
    (hz : ∀ p ∈ P, a =ᶠ[𝓝 p] fun _ => 0) :
    ContDiff ℝ 1 (fun x => a x • J x) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ P
  · apply (contDiffAt_const (c := (0 : Fin 3 → ℂ))).congr_of_eventuallyEq
    filter_upwards [hz x hx] with y hy
    simp only [hy, zero_smul]
  exact ha.contDiffAt.smul (hJ x hx).1

theorem div_zero_of_vanishing (J : Current) {a : Point 2 → ℝ}
    (hz : a =ᶠ[𝓝 u] fun _ => 0) : divField (fun x => a x • J x) u = 0 := by
  have he (i : Fin 3) : (fun x => (a x • J x) i) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [hz] with y hy
    simp only [hy, zero_smul, Pi.zero_apply]
  unfold divField
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(he i).fderiv_eq]
  simp

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
