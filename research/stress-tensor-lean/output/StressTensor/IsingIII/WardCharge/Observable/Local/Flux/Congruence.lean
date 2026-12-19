module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Density
import StressTensor.Ward.Test
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The integral of the divergence of a compact C¹ current vanishes.
Apply this to the difference of two cutoffs agreeing near each insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {P : Set (Point 2)} {J : Current} {χ ψ : RealTest} {u : Point 2}

theorem component_compact (hJ : HasCompactSupport J) (i : Fin 3) :
    HasCompactSupport (fun x => J x i) := by
  refine hJ.mono' fun x hx => ?_
  by_contra hn
  exact hx (congrFun (image_eq_zero_of_notMem_tsupport hn) i)

theorem component_deriv_integrable (hJ : ContDiff ℝ 1 J) (hc : HasCompactSupport J)
    (i : Fin 3) :
    Integrable (fun u => fderiv ℝ (fun x => J x i) u (Pi.single i 1)) volume :=
  (((contDiff_pi.mp hJ i).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).integrable_of_hasCompactSupport ((component_compact hc i).fderiv_apply ℝ _)

theorem div_integrable (hJ : ContDiff ℝ 1 J) (hc : HasCompactSupport J) :
    Integrable (divField J) volume :=
  integrable_finsetSum _ fun i _ => component_deriv_integrable hJ hc i

theorem integral_div_zero (hJ : ContDiff ℝ 1 J) (hc : HasCompactSupport J) :
    (∫ u, divField J u) = 0 := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  have hi := component_deriv_integrable hJ hc
  unfold divField
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hu : Integrable (fun x => J x i) volume :=
    (contDiff_pi.mp hJ i).continuous.integrable_of_hasCompactSupport (component_compact hc i)
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun _ : Point 2 => (1 : ℝ)) (g := fun x => J x i) (v := Pi.single i 1)
    (by simp) (by simpa using hi i) (by simpa using hu)
    (fun _ _ => differentiableAt_const _)
    (fun x _ => (contDiff_pi.mp hJ i).differentiable one_ne_zero x)
  simpa using he

theorem density_eq_div (hJ : regular P J)
    (hz : ∀ p ∈ P, (χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => 0) :
    density J χ = divField (fun x => χ x • J x) := by
  funext x
  by_cases hx : x ∈ P
  · rw [density_zero J (hz x hx), div_zero_of_vanishing J (hz x hx)]
  rw [div_smul (hJ x hx).1 (hJ x hx).2 (χ.differentiable x)]
  simp only [density, Ward.partial_apply]

/-- A test supported away from the insertions reads zero. -/
theorem charge_zero (hJ : regular P J) (hχ : HasCompactSupport ⇑χ)
    (hz : ∀ p ∈ P, (χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => 0) : charge J χ = 0 := by
  rw [charge, density_eq_div hJ hz]
  exact integral_div_zero (localized_smooth hJ (χ.smooth 1) hz) hχ.smul_right

theorem density_sub (J : Current) (χ ψ : RealTest) (u : Point 2) :
    density J (χ - ψ) u = density J χ u - density J ψ u := by
  have hd (i : Fin 3) :
      partialTest i (χ - ψ) u = partialTest i χ u - partialTest i ψ u := by
    simp only [partialTest, map_sub, sub_apply]
  simp only [density, hd, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]

/-- Equal constant germs at every insertion determine the same charge. -/
theorem charge_congr (hJ : regular P J) (hχ : HasCompactSupport ⇑χ)
    (hψ : HasCompactSupport ⇑ψ)
    (hc : ∀ p ∈ P, ∃ c : ℝ, (χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => c)
    (he : ∀ p ∈ P, (χ : Point 2 → ℝ) =ᶠ[𝓝 p] (ψ : Point 2 → ℝ)) :
    charge J χ = charge J ψ := by
  have hψ' (p) (hp : p ∈ P) : ∃ c : ℝ, (ψ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => c :=
    (hc p hp).imp fun _ h => (he p hp).symm.trans h
  have hz (p) (hp : p ∈ P) : (χ - ψ : RealTest) =ᶠ[𝓝 p] (fun _ => 0 : Point 2 → ℝ) := by
    filter_upwards [he p hp] with y hy
    change χ y - ψ y = 0
    rw [hy, sub_self]
  have h := charge_zero hJ (χ := χ - ψ) (hχ.sub hψ) hz
  unfold charge at h ⊢
  simp_rw [density_sub] at h
  rwa [integral_sub (density_integrable hJ hχ hc) (density_integrable hJ hψ hψ'),
    sub_eq_zero] at h

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
