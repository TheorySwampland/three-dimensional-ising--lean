module

public import UniqueCFT.Conformal.Spectrum.Path
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Commutator estimate for a field initially defined on the union of
positive-time heat ranges. A half-step of spare heat makes the field
differentiable there. Integrating the commutator costs one power of heat. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Diamond.Domain Filter Set MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} (hU : PositiveSpectrum U) (A B : E → E)
    {s t u C β : ℝ}

variable (hA : ∀ r : ℝ, 0 < r → ∃ L : E →L[ℝ] E, ∀ x, A ((groupHeat hU).T r x) = L x)
    (hd : ∀ r : ℝ, 0 < r → ∀ x, A ((groupHeat hU).T r x) ∈ U.generatorDomain)
    (hb : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ x, ‖B ((groupHeat hU).T r x)‖ ≤ C * r ^ (-β) * ‖x‖)
    (hc : ∀ r : ℝ, 0 < r → ∀ x,
      energy U (A ((groupHeat hU).T r x)) - A (energy U ((groupHeat hU).T r x)) = B ((groupHeat hU).T r x))

include hA in
theorem heated_field_continuous (hu : 0 < u) (y : E) :
    ContinuousOn (fun s => A ((groupHeat hU).T s ((groupHeat hU).T u y))) (Ici 0) := by
  obtain ⟨L,hL⟩ := hA u hu
  have h : ContinuousOn (fun s => (groupHeat hU).T s y) (Ici 0) := vertical_cont hU y
  refine (L.continuous.comp_continuousOn h).congr fun s hs => ?_
  rw [Function.comp_apply, ← hL, ← (groupHeat hU).add _ _ hu.le hs,
    ← (groupHeat hU).add _ _ hs hu.le, add_comm]

include hA in
theorem heated_field_derivative (hu : 0 < u) (y : E) (hs : 0 < s) :
    HasDerivAt (fun r => A ((groupHeat hU).T r ((groupHeat hU).T u y)))
      (-A (energy U ((groupHeat hU).T s ((groupHeat hU).T u y)))) s := by
  let w := (groupHeat hU).T (u/2) y
  have hp : 0 < u/2 := half_pos hu
  have hw : w ∈ U.generatorDomain := (smooth_heat hU hp y).mem
  obtain ⟨L,hL⟩ := hA (u/2) hp
  have he (r : ℝ) (hr : 0 ≤ r) : (groupHeat hU).T r ((groupHeat hU).T u y) =
      (groupHeat hU).T (u/2) ((groupHeat hU).T r w) := by
    unfold w
    rw [← (groupHeat hU).add _ _ hp.le hr, add_comm (u/2) r,
      (groupHeat hU).add _ _ hr hp.le, ← (groupHeat hU).add _ _ hp.le hp.le, add_halves]
  have h₁ : HasDerivAt (fun r => (groupHeat hU).T r w) (-((groupHeat hU).T s (energy U w))) s :=
    vertical_derivative hU hw hs
  have h₂ : HasDerivAt (fun r => L ((groupHeat hU).T r w)) (L (-((groupHeat hU).T s (energy U w)))) s :=
    L.hasFDerivAt.comp_hasDerivAt s h₁
  rw [he s hs.le, (heat_preserves_energy hU hp.le (heat_preserves_energy hU hs.le hw).1).2,
    (heat_preserves_energy hU hs.le hw).2, hL, ← map_neg]
  refine h₂.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with r hr
  rw [he r hr.le, hL]

include hA hd hc in
theorem commutator_derivative (hu : 0 < u) (y : E) (hs : s ∈ Ioo (0 : ℝ) t) :
    HasDerivAt (fun r => (groupHeat hU).T (t-r) (A ((groupHeat hU).T r ((groupHeat hU).T u y))))
      ((groupHeat hU).T (t-s) (B ((groupHeat hU).T s ((groupHeat hU).T u y)))) s := by
  rw [← hc s hs.1, sub_eq_add_neg (energy U _), add_comm (energy U _)]
  exact heat_path_derivative hU hs.2 (heated_field_derivative hU A hA hu y hs.1)
    (hd _ hs.1 _)

include hA hd hb hc in
theorem commutator_bound (hβ : β < 1) (ht : t ∈ Ioc (0 : ℝ) 1) (hu : 0 < u) (y : E) :
    ‖A ((groupHeat hU).T t ((groupHeat hU).T u y)) - (groupHeat hU).T t (A ((groupHeat hU).T u y))‖ ≤
      C / (1-β) * t ^ (1-β) * ‖(groupHeat hU).T u y‖ := by
  let F (r : ℝ) := (groupHeat hU).T (t-r) (A ((groupHeat hU).T r ((groupHeat hU).T u y)))
  have hF : ContinuousOn F (Icc 0 t) := heat_path_continuous hU
    ((heated_field_continuous hU A hA hu y).mono Icc_subset_Ici_self)
  have hD (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivAt F ((groupHeat hU).T (t-r) (B ((groupHeat hU).T r ((groupHeat hU).T u y)))) r :=
    commutator_derivative hU A B hA hd hc hu y hr
  have hβ' : -1 < -β := by linarith
  have hI : IntervalIntegrable (fun r : ℝ => C * r ^ (-β) * ‖(groupHeat hU).T u y‖) volume 0 t :=
    ((intervalIntegral.intervalIntegrable_rpow' hβ').const_mul C).mul_const _
  have H := norm_sub_le_integral_of_norm_deriv_le_of_le ht.1.le hF
    (fun r hr => (hD r hr).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall (fun r hr => by
      rw [(hD r hr).deriv]
      exact ((groupHeat hU).contract _ (sub_nonneg.mpr hr.2.le) _).trans
        (hb r ⟨hr.1,hr.2.le.trans ht.2⟩ ((groupHeat hU).T u y)))) hI
  simp only [F, sub_self, sub_zero, (groupHeat hU).zero, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl hβ'),
    show -β + 1 = 1-β by ring, Real.zero_rpow (sub_pos.mpr hβ).ne'] at H
  exact H.trans_eq (by ring)

end UniqueCFT.GNS.Spectrum
end
