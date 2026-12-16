module

public import UniqueCFT.Conformal.Modular.Bisognano.Frequency
public import UniqueCFT.Conformal.Modular.Bisognano.Boundary
public import UniqueCFT.Conformal.Modular.Inclusion.Strip
public import UniqueCFT.Analysis.Modular.Bisognano.Schwartz
public import UniqueCFT.Field.Spectrum.Packet

/-!
# Continuation of an actual Wightman word across the boost strip

The compact physical test was Fourier transformed after complex
boosting. The spectral condition identifies the two real boundary
values. Covariance throughout the strip then follows from its lower
boundary and supplies a uniform norm estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Complex MeasureTheory OSReconstruction GNS QFTInfra.Foundation
open scoped Real

open GNS.Spectrum GNS.Spectrum.Wick QFTInfra.WightmanAxiom Diamond

variable {n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2} (h : Pair E R) (u : WedgeWord n)

/-- A vector analytic in the boost strip in the original GNS space. -/
def continuation (z : ℂ) : GNS.space R :=
  h.joint n (physicalTest n ((frequency_rapid u).test z))

theorem continuation_hol : DifferentiableOn ℂ (continuation h u) Borchers.interior :=
  (frequency_rapid u).diff ((h.joint n).comp (physicalTest n)) Borchers.interior_open
    (Borchers.interior_le.trans Borchers.punctured_le)

theorem continuation_cont : ContinuousOn (continuation h u) Borchers.strip :=
  (frequency_rapid u).cont ((h.joint n).comp (physicalTest n))
    ((isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const))

theorem continuation_lower (t : ℝ) :
    continuation h u t = (boostGroup R 0).U t (u.vector R) :=
  joint_lower h u t _ (physical_kernel u (Inclusion.base_point t))

theorem continuation_upper (t : ℝ) :
    continuation h u (t + π * I) = reflectionMap R ((boostGroup R 0).U t (u.vector R)) :=
  joint_upper h u t _ (physical_kernel u (Inclusion.top_point t))

theorem continuation_zero : continuation h u 0 = u.vector R := by
  simpa only [ofReal_zero, OneParameterUnitaryGroup.zero, one_apply_eq_self] using
    continuation_lower h u 0

theorem continuation_top :
    continuation h u (π * I) = reflectionMap R (u.vector R) := by
  simpa only [ofReal_zero, zero_add, OneParameterUnitaryGroup.zero, one_apply_eq_self] using
    continuation_upper h u 0

theorem continuation_covariant (t : ℝ) {z : ℂ} (hz : z ∈ Borchers.interior) :
    continuation h u (t+z) = (boostGroup R 0).U t (continuation h u z) := by
  refine Inclusion.strip_unique_interior
    ((continuation_hol h u).comp (differentiable_const (t:ℂ) |>.add differentiable_id).differentiableOn ?_)
    ((continuation_cont h u).comp (continuous_const.add continuous_id).continuousOn ?_)
    (((boostGroup R 0).U t).differentiable.comp_differentiableOn (continuation_hol h u))
    (((boostGroup R 0).U t).continuous.comp_continuousOn (continuation_cont h u)) ?_ hz
  · intro w hw
    change 0 < ((t : ℂ) + w).im ∧ ((t : ℂ) + w).im < π
    simpa using (show 0 < w.im ∧ w.im < π from hw)
  · intro w hw
    change 0 ≤ ((t : ℂ) + w).im ∧ ((t : ℂ) + w).im ≤ π
    simpa using (show 0 ≤ w.im ∧ w.im ≤ π from hw)
  · intro s
    change continuation h u ((t:ℂ) + s) = (boostGroup R 0).U t (continuation h u s)
    rw [← ofReal_add, continuation_lower, continuation_lower,
      OneParameterUnitaryGroup.add, ContinuousLinearMap.comp_apply]

/-- The real part of complex time contributes only a unitary. -/
theorem continuation_bound :
    ∃ C : ℝ, ∀ z ∈ Borchers.strip, ‖continuation h u z‖ ≤ C := by
  let vertical (t : ℝ) := (t : ℂ) * I
  have hm : Set.MapsTo vertical (Set.Icc 0 π) Borchers.strip := by
    intro t ht
    change 0 ≤ (vertical t).im ∧ (vertical t).im ≤ π
    simpa [vertical] using (show 0 ≤ t ∧ t ≤ π from ht)
  have hc := (continuation_cont h u).comp
    (show Continuous vertical from continuous_ofReal.mul continuous_const).continuousOn hm
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C ‖u.vector R‖, fun z hz => ?_⟩
  have he := re_add_im z
  rcases hz.1.eq_or_lt with hlo | hlo
  · have ht : (z.re : ℂ) = z := Complex.ext rfl hlo
    rw [← ht, continuation_lower, norm_group]
    exact le_max_right _ _
  rcases hz.2.eq_or_lt with hhi | hhi
  · rw [hhi] at he
    rw [← he, continuation_upper, (reflectionMap R).norm_map, norm_group]
    exact le_max_right _ _
  have hh : vertical z.im ∈ Borchers.interior := by
    change 0 < (vertical z.im).im ∧ (vertical z.im).im < π
    simpa [vertical] using And.intro hlo hhi
  have ht := continuation_covariant h u z.re hh
  unfold vertical at ht
  rw [he] at ht
  rw [ht, norm_group]
  exact (hC z.im hz).trans (le_max_left _ _)

end UniqueCFT.Modular.Bisognano
end
