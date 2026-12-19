module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Basic
public import UniqueCFT.Conformal.Domain.TraceFrame
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Divergence on a finite time interval with uniformly compact spatial
support. Smoothness is needed only on the closed slab. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Slab

open Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped Topology ContDiff

variable {a t : ℝ} {K : Set Place} {f : Point 2 → ℂ} {F : Flux.Current}

theorem slice_integrable (hK : IsCompact K)
    (hc : ∀ y, ContinuousAt f (Plane.join t y))
    (hz : ∀ p, Plane.foot p ∉ K → f p = 0) :
    Integrable (fun y => f (Plane.join t y)) volume := by
  have hj : Continuous (Plane.join t) := Plane.continuous_join.comp (.prodMk_right t)
  have h : Continuous (fun y => f (Plane.join t y)) :=
    continuous_iff_continuousAt.mpr fun y => (hc y).comp hj.continuousAt
  refine h.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK ?_)
  intro y hy
  exact by_contra fun hn => hy (hz _ (by simpa only [Plane.foot_join] using hn))

/-- A single compact spatial support gives joint integrability, including
the time dependence required for Fubini. -/
theorem slab_integrable (ha : 0 ≤ a) (hK : IsCompact K)
    (hc : ∀ p, |p 0| ≤ a → ContinuousAt f p)
    (hz : ∀ p, Plane.foot p ∉ K → f p = 0) :
    Integrable (fun z : ℝ × Place => f (Plane.join z.1 z.2))
      ((volume.restrict (Set.uIoc (-a) a)).prod volume) := by
  rw [Set.uIoc_of_le (neg_le_self ha), Measure.restrict_prod_eq_prod_univ]
  have hi : IntegrableOn (fun z : ℝ × Place => f (Plane.join z.1 z.2))
      (Set.Icc (-a) a ×ˢ K) (volume.prod volume) := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod hK) ?_
    intro z hz'
    have ht : |Plane.join z.1 z.2 0| ≤ a := by
      rw [Plane.join_zero]
      exact abs_le.mpr hz'.1
    exact ((hc _ ht).comp (f := fun w : ℝ × Place => Plane.join w.1 w.2) (x := z)
      Plane.continuous_join.continuousAt).continuousWithinAt
  refine hi.of_forall_sdiff_eq_zero (measurableSet_Ioc.prod MeasurableSet.univ) ?_
  intro z hz'
  apply hz
  rw [Plane.foot_join]
  exact fun h => hz'.2 ⟨Set.Ioc_subset_Icc_self hz'.1.1, h⟩

private theorem derivative_zero (hK : IsCompact K)
    (hz : ∀ p, Plane.foot p ∉ K → f p = 0) (v : Point 2) (p : Point 2)
    (hp : Plane.foot p ∉ K) : fderiv ℝ f p v = 0 := by
  have he : f =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [Plane.continuous_foot.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds hp)] with q hq
    exact hz q hq
  simp [he.fderiv_eq]

private theorem space_parts (hK : IsCompact K)
    (hc : ∀ y, ContDiffAt ℝ 1 f (Plane.join t y))
    (hz : ∀ p, Plane.foot p ∉ K → f p = 0) (i : Fin 2) :
    (∫ y, fderiv ℝ f (Plane.join t y) (Pi.single i.succ 1)) = 0 := by
  let : Measure.IsAddHaarMeasure (volume : Measure Place) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure ℝ))
  have hg := slice_integrable hK (fun y => (hc y).continuousAt) hz
  have hg' := slice_integrable (t := t) hK
    (fun y => ((hc y).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
    (derivative_zero hK hz (Pi.single i.succ 1))
  have hd (y : Place) :
      HasLineDerivAt ℝ (fun x => f (Plane.join t x))
        (fderiv ℝ f (Plane.join t y) (Pi.single i.succ 1)) y (Pi.single i 1) := by
    have he (r : ℝ) : Plane.join t (y + r • Pi.single i 1) =
        Plane.join t y + r • Pi.single i.succ 1 := by
      funext j
      cases j using Fin.cases <;> simp [Pi.single_apply]
    unfold HasLineDerivAt
    simp_rw [he]
    exact ((hc y).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt _
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ) (v := Pi.single i 1)
    (f := fun _ : Place => (1 : ℂ)) (f' := fun _ => 0)
    (g := fun y => f (Plane.join t y))
    (g' := fun y => fderiv ℝ f (Plane.join t y) (Pi.single i.succ 1))
    (by simp) (by simpa using hg') (by simpa using hg)
    (fun _ _ => hasDerivAt_const (0 : ℝ) (1 : ℂ)) (fun y _ => hd y)
  simpa using h

private theorem time_parts (ha : 0 ≤ a) (hK : IsCompact K)
    (hc : ∀ p, |p 0| ≤ a → ContDiffAt ℝ 1 f p)
    (hz : ∀ p, Plane.foot p ∉ K → f p = 0) :
    (∫ t in -a..a, ∫ y, fderiv ℝ f (Plane.join t y) (Pi.single 0 1)) =
      (∫ y, f (Plane.join a y)) - ∫ y, f (Plane.join (-a) y) := by
  have hd (p : Point 2) (hp : |p 0| ≤ a) :
      ContinuousAt (fun q => fderiv ℝ f q (Pi.single 0 1)) p :=
    ((hc p hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hi := slab_integrable ha hK hd (derivative_zero hK hz (Pi.single 0 1))
  have hj (t) (ht : |t| ≤ a) := slice_integrable (t := t) hK
    (fun y => (hc (Plane.join t y) (by rw [Plane.join_zero]; exact ht)).continuousAt) hz
  rw [intervalIntegral_integral_swap (f := fun t y =>
    fderiv ℝ f (Plane.join t y) (Pi.single 0 1)) hi,
    ← integral_sub (hj a (abs_of_nonneg ha).le) (hj (-a) (by rw [abs_neg, abs_of_nonneg ha]))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have ht (t) (ht : t ∈ Set.uIcc (-a) a) : |Plane.join t y 0| ≤ a := by
    rw [Set.uIcc_of_le (neg_le_self ha)] at ht
    rw [Plane.join_zero]
    exact abs_le.mpr ht
  have hline (t : ℝ) : HasDerivAt (fun r => Plane.join r y) (Pi.single 0 1) t := by
    apply hasDerivAt_pi.mpr
    intro i
    cases i using Fin.cases
    · simpa only [Plane.join_zero, Pi.single_eq_same] using hasDerivAt_id' t
    · rename_i i
      simpa only [Plane.join_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero i)] using
        hasDerivAt_const t (y i)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => f (Plane.join t y)) (fun t h => ?_) (ContinuousOn.intervalIntegrable ?_)
  · exact ((hc _ (ht t h)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hline t)
  · intro t h
    exact ((hd _ (ht t h)).comp (f := fun r => Plane.join r y) (x := t)
      (hline t).continuousAt).continuousWithinAt

/-- The spatial derivatives integrate to zero on each slice. The time
derivative gives the top face minus the bottom face. -/
theorem integral_div (ha : 0 ≤ a) (hK : IsCompact K)
    (hc : ∀ p, |p 0| ≤ a → ContDiffAt ℝ 1 F p)
    (hz : ∀ p, Plane.foot p ∉ K → F p = 0) :
    (∫ t in -a..a, ∫ y, Flux.divField F (Plane.join t y)) =
      (∫ y, F (Plane.join a y) 0) - ∫ y, F (Plane.join (-a) y) 0 := by
  have hd (i : Fin 3) (p : Point 2) (hp : |p 0| ≤ a) : ContDiffAt ℝ 1 (fun q => F q i) p :=
    contDiffAt_pi.mp (hc p hp) i
  have he (i : Fin 3) (p) (hp : Plane.foot p ∉ K) : F p i = 0 := congrFun (hz p hp) i
  refine Eq.trans ?_ (time_parts ha hK (hd 0) (he 0))
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (neg_le_self ha)] at ht
  have hm (i) (y) : ContDiffAt ℝ 1 (fun q => F q i) (Plane.join t y) :=
    hd i _ (by rw [Plane.join_zero]; exact abs_le.mpr ht)
  have hi (i : Fin 3) := slice_integrable (t := t) hK
    (fun y => ((hm i y).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
    (derivative_zero hK (he i) (Pi.single i 1))
  unfold Flux.divField
  rw [integral_finsetSum _ (fun i _ => hi i), Fin.sum_univ_succ]
  exact add_eq_left.mpr (Finset.sum_eq_zero fun i _ =>
    space_parts hK (hm i.succ) (he i.succ) i)

end StressTensor.IsingIII.WardCharge.Observable.Local.Slab
end
