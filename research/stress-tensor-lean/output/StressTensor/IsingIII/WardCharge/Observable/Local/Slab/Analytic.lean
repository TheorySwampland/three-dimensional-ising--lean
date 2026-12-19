module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Slab.Basic
public import StressTensor.IsingIII.WardCharge.Observable.Local.Line.Integral
import Mathlib.Analysis.Analytic.Constructions

/-! The derivative of the spatial cutoff vanishes on a neighborhood of
the marked insertion. This allows direct continuation of the integrated
wall, even though the two complete time slices need not agree there. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Slab

open Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped Topology ContDiff SchwartzMap

variable {P : Set (Point 2)} {J : Flux.Current} {a t : ℝ} {η : 𝓢(Place, ℝ)}

private def transverse (J : Flux.Current) (p : Point 2 × Place) : ℂ :=
  ∑ i : Fin 2, (p.2 i : ℂ) * J p.1 i.succ

private theorem transverse_analytic {p : Point 2 × Place}
    (h : ∀ i, AnalyticAt ℝ (fun x => J x i) p.1) : AnalyticAt ℝ (transverse J) p := by
  have hm (i : Fin 2) :
      AnalyticAt ℝ (fun q : Point 2 × Place => (q.2 i : ℂ) * J q.1 i.succ) p := by
    let L : Place →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact ((Complex.ofRealCLM.analyticAt _).comp ((L.analyticAt _).comp analyticAt_snd)).mul
      ((h i.succ).comp analyticAt_fst)
  unfold transverse
  simp only [Fin.sum_univ_two]
  exact (hm 0).add (hm 1)

/-- A disk on which the side reading is holomorphic in Euclidean
time. Analyticity is used only away from the insertion in the middle
slice. The cutoff itself may be any smooth compact plateau. -/
theorem side_extension
    (hJ : ∀ y : Place, y ≠ 0 → ∀ i, AnalyticAt ℝ (fun p => J p i) (Plane.join 0 y))
    (hη : HasCompactSupport ⇑η) (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1) :
    ∃ (r : ℝ) (H : ℂ → ℂ), 0 < r ∧ DifferentiableOn ℂ H (Metric.ball 0 r) ∧
      ∀ t : ℝ, |t| < r → H t = side J η t := by
  let K := tsupport (fderiv ℝ η)
  have hK : IsCompact K := hη.fderiv ℝ
  have h0 : (0 : Place) ∉ K := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hη₀.eventuallyEq_nhds] with y hy
    simp [hy.fderiv_eq]
  let g : Place → Point 2 × Place :=
    fun y => (Plane.join 0 y,fun i => fderiv ℝ η y (Pi.single i 1))
  have hg : Continuous g :=
    (Plane.continuous_join.comp (continuous_const.prodMk continuous_id)).prodMk
      (continuous_pi fun _ => ((η.smooth 1).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  let e : Point 2 × Place := (Pi.single 0 1,0)
  have he : ‖e‖ ≤ 1 := by simp [e,Prod.norm_def,Pi.norm_single]
  have hA (y : Place) (hy : y ∈ K) : AnalyticAt ℝ (transverse J) (g y) :=
    transverse_analytic (hJ y (fun h => h0 (h ▸ hy)))
  obtain ⟨r,H,hr,hd,hH⟩ := Line.integral_extension (μ := volume) hK hg hA he
  refine ⟨r,H,hr,hd,?_⟩
  intro t ht
  have heq (y : Place) : t • e + g y =
      (Plane.join t y, fun i => fderiv ℝ η y (Pi.single i 1)) := by
    refine Prod.ext ?_ ?_
    · funext i
      cases i using Fin.cases <;> simp [e,g]
    simp [e,g]
  rw [hH t ht]
  simp_rw [heq]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz : fderiv ℝ η y = 0 := image_eq_zero_of_notMem_tsupport hy
  simp [transverse,hz]

end StressTensor.IsingIII.WardCharge.Observable.Local.Slab
end
