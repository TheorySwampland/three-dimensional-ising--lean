module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Slab.Face
public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv

/-! Recover the complex derivative of the time component on both
half disks from its Euclidean restriction. The relation between the
face and the wall is proved on every unoccupied time interval. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Side

open Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open Complex Metric
open scoped Topology SchwartzMap

variable {F G : ℂ → ℂ} {r : ℝ}

private theorem half_disk (hf : DifferentiableOn ℂ F (offAxis r))
    (hg : DifferentiableOn ℂ G (offAxis r))
    (he : ∀ t : ℝ, |t| < r → t ≠ 0 → F (t * I) = G (t * I))
    {S : Set ℂ} (hs : IsOpen S) (hv : Convex ℝ S) (hn : ∀ z ∈ S, z.im ≠ 0)
    {z : ℂ} (hz : ‖z‖ < r) (h : z ∈ S) (h' : (z.im : ℂ) * I ∈ S) :
    F z = G z := by
  have ho := (isOpen_ball (x := (0 : ℂ)) (ε := r)).inter hs
  have hsub : ball 0 r ∩ S ⊆ offAxis r :=
    fun w hw => ⟨mem_ball_zero_iff.mp hw.1,hn w hw.2⟩
  have ht : |z.im| < r := (abs_im_le_norm z).trans_lt hz
  have hp : (z.im : ℂ) * I ∈ ball (0:ℂ) r ∩ S :=
    ⟨by simpa [mem_ball_zero_iff,norm_mul] using ht,h'⟩
  refine ((hf.mono hsub).analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure
    ((hg.mono hsub).analyticOnNhd ho) ((convex_ball _ _).inter hv).isPreconnected hp ?_
    (show z ∈ ball 0 r ∩ S from ⟨mem_ball_zero_iff.mpr hz,h⟩)
  have hlim := ((continuous_ofReal.mul (continuous_const (y := I))).tendsto z.im).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi z.im))
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds ht),
    mem_nhdsWithin_of_mem_nhds (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
      (show z.im ≠ 0 from hn z h))] with t (htu : z.im < t) htr ht₀
  refine ⟨he t htr ht₀,?_⟩
  intro heq
  exact htu.ne' (ofReal_injective (mul_right_cancel₀ I_ne_zero heq))

theorem eq_vertical (hf : DifferentiableOn ℂ F (offAxis r))
    (hg : DifferentiableOn ℂ G (offAxis r))
    (he : ∀ t : ℝ, |t| < r → t ≠ 0 → F (t * I) = G (t * I)) :
    Set.EqOn F G (offAxis r) := by
  intro z hz
  rcases lt_or_gt_of_ne hz.2 with h|h
  · exact half_disk hf hg he (isOpen_lt continuous_im continuous_const)
      (convex_halfSpace_im_lt 0) (fun _ hw => ne_of_lt hw) hz.1 h (by simpa using h)
  exact half_disk hf hg he (isOpen_lt continuous_const continuous_im)
    (convex_halfSpace_im_gt 0) (fun _ hw => ne_of_gt hw) hz.1 h (by simpa using h)

variable {P : Set (Point 2)} {J : Flux.Current} {η : 𝓢(Place, ℝ)}

private theorem on_axis (hf : DifferentiableOn ℂ F (offAxis r))
    (hface : ∀ t : ℝ, |t| < r → t ≠ 0 → F (t * I) = -I * Slab.face J η t)
    (hJ : Flux.regular P J) (hp : ∀ p ∈ P, |p 0| < r → p 0 = 0)
    (hη : HasCompactSupport ⇑η) (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hc : ContinuousOn (Slab.side J η) (Set.Ioo (-r) r))
    (t : ℝ) (ht : |t| < r) (hn : t ≠ 0) :
    deriv F (t * I) = -Slab.side J η t := by
  have hd : HasDerivAt (Slab.face J η) (Slab.side J η t) t := by
    obtain ⟨hl,hu⟩ := abs_lt.mp ht
    have hr := (abs_nonneg t).trans_lt ht
    rcases lt_or_gt_of_ne hn with h|h
    · refine Slab.face_hasDerivAt (Set.mem_Ioo.mpr ⟨hl,h⟩) hJ ?_ hη hη₀
        (hc.mono (Set.Ioo_subset_Ioo le_rfl hr.le))
      intro p hP hh
      exact hh.2.ne (hp p hP (abs_lt.mpr ⟨hh.1,hh.2.trans hr⟩))
    refine Slab.face_hasDerivAt (Set.mem_Ioo.mpr ⟨h,hu⟩) hJ ?_ hη hη₀
      (hc.mono (Set.Ioo_subset_Ioo (neg_lt_zero.mpr hr).le le_rfl))
    intro p hP hh
    exact hh.1.ne' (hp p hP (abs_lt.mpr ⟨(neg_lt_zero.mpr hr).trans hh.1,hh.2⟩))
  have hmem : (t:ℂ) * I ∈ offAxis r := ⟨by simpa [norm_mul] using ht,by simpa using hn⟩
  have hline : HasDerivAt (fun u : ℝ => (u : ℂ) * I) I t := by
    simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const I
  have h₁ := (hf.differentiableAt ((isOpen_offAxis _).mem_nhds hmem)).hasDerivAt.comp t hline
  have h₂ : HasDerivAt (fun u : ℝ => F (u * I)) (-I * Slab.side J η t) t := by
    refine (hd.const_mul (-I)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht,
      isOpen_ne_fun continuous_id continuous_const |>.mem_nhds (show t ≠ 0 from hn)]
      with u hu hu'
    exact hface u hu hu'
  exact mul_right_cancel₀ I_ne_zero ((h₁.unique h₂).trans (by ring))

/-- A holomorphic extension of the spatial wall fixes the derivative
of the integrated time component, with the Wick sign. -/
theorem derivative_of_face (hf : DifferentiableOn ℂ F (offAxis r))
    (hface : ∀ t : ℝ, |t| < r → t ≠ 0 → F (t * I) = -I * Slab.face J η t)
    (hJ : Flux.regular P J) (hp : ∀ p ∈ P, |p 0| < r → p 0 = 0)
    (hη : HasCompactSupport ⇑η) (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hg : DifferentiableOn ℂ G (ball 0 r))
    (hs : ∀ t : ℝ, |t| < r → G (t * I) = -Slab.side J η t) :
    ∀ z : ℂ, ‖z‖ < r → z.im ≠ 0 → HasDerivAt F (G z) z := by
  have hc : ContinuousOn (Slab.side J η) (Set.Ioo (-r) r) := by
    have hw : Set.MapsTo (fun t : ℝ => (t:ℂ) * I) (Set.Ioo (-r) r) (ball 0 r) :=
      fun t ht => by simpa [mem_ball_zero_iff,norm_mul] using (abs_lt.mpr ht : |t| < r)
    refine (hg.continuousOn.comp (continuous_ofReal.mul continuous_const).continuousOn hw).neg.congr ?_
    intro t ht
    change Slab.side J η t = -G (t * I)
    rw [hs t (abs_lt.mpr ht),neg_neg]
  have hd := eq_vertical (hf.deriv (isOpen_offAxis _))
    (hg.mono (fun _ h => mem_ball_zero_iff.mpr h.1)) (fun t ht hn =>
      (on_axis hf hface hJ hp hη hη₀ hc t ht hn).trans (hs t ht).symm)
  intro z hz hn
  rw [← hd (show z ∈ offAxis r from ⟨hz,hn⟩)]
  exact (hf.differentiableAt ((isOpen_offAxis r).mem_nhds ⟨hz,hn⟩)).hasDerivAt

end StressTensor.IsingIII.WardCharge.Observable.Local.Side
end
