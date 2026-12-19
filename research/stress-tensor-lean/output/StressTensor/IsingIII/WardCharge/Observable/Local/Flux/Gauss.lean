module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Congruence
public import StressTensor.IsingIII.WardCharge.Surface.Ball.Gauss
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Extend the real Gauss formula on physical balls to complex currents.
Real and imaginary parts use the same oriented area measure. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {J : Current} {r : ℝ}

theorem sphereFlux_integrable (o : Point 2) (r : ℝ)
    (hJ : ∀ w, ContinuousAt J (Surface.point o r w)) :
    Integrable (sphereFlux J o r) Surface.area := by
  have hp : Continuous (Surface.point o r) :=
    (Surface.point_continuous o).comp (continuous_const.prodMk continuous_id)
  have hj : Continuous (fun w => J (Surface.point o r w)) :=
    continuous_iff_continuousAt.mpr fun w =>
      (hJ w).comp (f := Surface.point o r) hp.continuousAt
  have hs : Continuous (sphereFlux J o r) := by
    unfold sphereFlux flux
    refine continuous_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ => ?_
    exact (Complex.continuous_ofReal.comp
        ((continuous_apply i).comp Surface.normal_continuous)).mul ((continuous_apply i).comp hj)
  exact hs.integrable_of_hasCompactSupport (.of_compactSpace _)

private def project (L : ℂ →L[ℝ] ℝ) (J : Current) (u : Point 2) : Point 2 :=
  fun i => L (J u i)

private theorem project_smooth (L : ℂ →L[ℝ] ℝ) (hJ : ContDiff ℝ 1 J) :
    ContDiff ℝ 1 (project L J) :=
  contDiff_pi.mpr fun i => L.contDiff.comp (contDiff_pi.mp hJ i)

private theorem project_compact (L : ℂ →L[ℝ] ℝ) (hJ : HasCompactSupport J) :
    HasCompactSupport (project L J) := by
  refine hJ.mono' fun u hu => ?_
  by_contra hn
  exact hu (by ext i; simp [project, image_eq_zero_of_notMem_tsupport hn])

private theorem project_div (L : ℂ →L[ℝ] ℝ) (hJ : ContDiff ℝ 1 J) (u : Point 2) :
    Surface.divField (project L J) u = L (divField J u) := by
  unfold Surface.divField divField
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := ((contDiff_pi.mp hJ i).differentiable one_ne_zero u).hasFDerivAt
  change fderiv ℝ (L ∘ fun x => J x i) u (Pi.single i 1) = _
  rw [(L.hasFDerivAt.comp u hd).fderiv, ContinuousLinearMap.comp_apply]

private theorem project_flux (L : ℂ →L[ℝ] ℝ) (J : Current) (u n : Point 2) :
    project L J u ⬝ᵥ n = L (flux J u n) := by
  simp only [project, dotProduct, flux, map_sum, ← Complex.real_smul, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The angular integral is multiplied by the square of the physical
radius, with no averaging factor. -/
theorem ball_gauss (o : Point 2) (hr : 0 < r) (hJ : ContDiff ℝ 1 J)
    (hc : HasCompactSupport J) :
    (∫ u in Surface.Ball.interiorSet o r, divField J u) =
      (r ^ 2 : ℝ) • ∫ w, sphereFlux J o r w ∂Surface.area := by
  have hi : IntegrableOn (divField J) (Surface.Ball.interiorSet o r) volume :=
    (div_integrable hJ hc).integrableOn
  have hb := sphereFlux_integrable (J := J) o r (fun _ => hJ.continuous.continuousAt)
  have h (L : ℂ →L[ℝ] ℝ) :
      L (∫ u in Surface.Ball.interiorSet o r, divField J u) =
        L ((r ^ 2 : ℝ) • ∫ w, sphereFlux J o r w ∂Surface.area) := by
    rw [← L.integral_comp_comm hi, map_smul, ← L.integral_comp_comm hb, smul_eq_mul]
    simpa only [project_div L hJ, project_flux, sphereFlux] using
      Surface.Ball.gauss o hr _ (project_smooth L hJ) (project_compact L hc)
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
