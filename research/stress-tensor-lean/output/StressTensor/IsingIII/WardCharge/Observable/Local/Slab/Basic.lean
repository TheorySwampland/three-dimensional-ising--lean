module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Slab.Integration
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! The two boundary readings of a spatially cut off current. At the
anchor the spatial derivative vanishes on an entire neighborhood. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Slab

open Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped Topology ContDiff SchwartzMap

variable {P : Set (Point 2)} {J : Flux.Current} {a t : ℝ} {η : 𝓢(Place, ℝ)}

def face (J : Flux.Current) (η : 𝓢(Place, ℝ)) (t : ℝ) : ℂ :=
  ∫ y, (η y : ℂ) * J (Plane.join t y) 0

def sideDensity (J : Flux.Current) (η : 𝓢(Place, ℝ)) (p : Point 2) : ℂ :=
  ∑ i : Fin 2, (fderiv ℝ η (Plane.foot p) (Pi.single i 1) : ℂ) * J p i.succ

def side (J : Flux.Current) (η : 𝓢(Place, ℝ)) (t : ℝ) : ℂ :=
  ∫ y, ∑ i : Fin 2, (fderiv ℝ η y (Pi.single i 1) : ℂ) * J (Plane.join t y) i.succ

theorem side_eq (J : Flux.Current) (η : 𝓢(Place, ℝ)) (t : ℝ) :
    side J η t = ∫ y, sideDensity J η (Plane.join t y) := by
  simp only [side, sideDensity, Plane.foot_join]

theorem face_integrable (hJ : Flux.regular P J) (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hη : HasCompactSupport ⇑η) (ht : |t| ≤ a) (ht₀ : t ≠ 0) :
    Integrable (fun y => (η y : ℂ) * J (Plane.join t y) 0) volume := by
  have hc (y : Place) : Plane.join t y ∉ P := by
    intro hy
    have he := hP _ hy (by rw [Plane.join_zero]; exact ht)
    exact ht₀ (by simpa only [Plane.join_zero, Pi.zero_apply] using congrFun he 0)
  have hi := slice_integrable (t := t)
    (f := fun p => (η (Plane.foot p) : ℂ) * J p 0) hη
    (fun y => (Complex.continuous_ofReal.comp (η.continuous.comp
      Plane.continuous_foot)).continuousAt.mul (contDiffAt_pi.mp (hJ _ (hc y)).1 0).continuousAt)
    (fun _ hp => by simp [image_eq_zero_of_notMem_tsupport hp])
  simpa only [Plane.foot_join] using hi

theorem face_sub (ha : 0 < a) (hJ : Flux.regular P J) (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hη : HasCompactSupport ⇑η) :
    face J η (-a) - face J η a =
      ∫ y, (η y : ℂ) * (J (Plane.join (-a) y) 0 - J (Plane.join a y) 0) := by
  have hb := face_integrable hJ hP hη (t := -a) (by rw [abs_neg, abs_of_pos ha]) (neg_ne_zero.mpr ha.ne')
  have ht := face_integrable hJ hP hη (abs_of_pos ha).le ha.ne'
  unfold face
  rw [← integral_sub hb ht]
  simp only [mul_sub]

theorem sideDensity_zero (J : Flux.Current) {p : Point 2} {c : ℝ}
    (hc : (η : Place → ℝ) =ᶠ[𝓝 (Plane.foot p)] fun _ => c) :
    sideDensity J η p = 0 := by
  simp [sideDensity, hc.fderiv_eq]

theorem sideDensity_continuousAt (hJ : Flux.regular P J)
    (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1) (p : Point 2) (hp : |p 0| ≤ a) :
    ContinuousAt (sideDensity J η) p := by
  by_cases hn : p ∈ P
  · have heq := hP p hn hp
    subst p
    refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
    have he : ∀ᶠ q in 𝓝 (0 : Point 2), (η : Place → ℝ) =ᶠ[𝓝 (Plane.foot q)] fun _ => 1 :=
      (Plane.continuous_foot.tendsto 0).eventually hη₀.eventuallyEq_nhds
    exact he.mono fun q hq => sideDensity_zero J hq
  unfold ContinuousAt sideDensity
  refine tendsto_finsetSum _ fun i _ => ?_
  have hc : Continuous (fun x => fderiv ℝ η x (Pi.single i 1)) :=
    ((η.smooth 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ((Complex.continuous_ofReal.comp (hc.comp Plane.continuous_foot)).tendsto p).mul
    (contDiffAt_pi.mp (hJ _ hn).1 i.succ).continuousAt

theorem sideDensity_integrable (hJ : Flux.regular P J) (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hη : HasCompactSupport ⇑η) (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (ht : |t| ≤ a) : Integrable (fun y => sideDensity J η (Plane.join t y)) volume :=
  slice_integrable hη
    (fun y => sideDensity_continuousAt hJ hP hη₀ (Plane.join t y)
      (by rw [Plane.join_zero]; exact ht))
    (fun p hp => sideDensity_zero J (p := p) (notMem_tsupport_iff_eventuallyEq.mp hp))

theorem side_integrable (ha : 0 < a) (hJ : Flux.regular P J)
    (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hη : HasCompactSupport ⇑η) (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1) :
    IntervalIntegrable (side J η) volume (-a) a := by
  have hi := slab_integrable ha.le hη (sideDensity_continuousAt hJ hP hη₀)
    (fun p hp => sideDensity_zero J (p := p) (notMem_tsupport_iff_eventuallyEq.mp hp))
  unfold side
  rw [intervalIntegrable_iff]
  simpa only [IntegrableOn, sideDensity, Plane.foot_join] using! hi.integral_prod_left

end StressTensor.IsingIII.WardCharge.Observable.Local.Slab
end
