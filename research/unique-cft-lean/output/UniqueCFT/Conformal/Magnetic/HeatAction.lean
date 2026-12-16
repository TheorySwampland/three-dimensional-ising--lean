module

public import UniqueCFT.Conformal.Magnetic.Scale
public import UniqueCFT.Conformal.Spectrum.Path
public import UniqueCFT.Conformal.Domain.Mollify

/-! Scaling of a positive translation group extends to its heat axis.
At positive heat time the derivative along a dilation has two terms.
The unheated vector only needs a derivative for the dilation group. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter MeasureTheory GNS.Spectrum Diamond.Domain
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U V : OneParameterUnitaryGroup E} (hu : PositiveSpectrum U)
    (hs : ∀ s t x, V.U s (U.U t x) = U.U (Real.exp s * t) (V.U s x))
    {r : ℝ} {x y : E}

include hs in
theorem scale_heat_action (hr : 0 ≤ r) (s : ℝ) (x : E) :
    V.U s ((groupHeat hu).T r x) = (groupHeat hu).T (Real.exp s * r) (V.U s x) := by
  have he := ((upper hu x).map (V.U s) (fun y => (norm_orbit V s y).le)).unique
    ((upper hu (V.U s x)).scale (Real.exp_pos s)) (fun t => by
      rw [← Complex.ofReal_mul, continuation_real, continuation_real, hs])
    (show 0 ≤ (vertical r).im by simpa using hr)
  rw [vertical, ← mul_assoc, ← Complex.ofReal_mul] at he
  exact he

theorem heat_derivative (hr : 0 < r) (x : E) :
    HasDerivAt (fun u => (groupHeat hu).T u x)
      (-energy U ((groupHeat hu).T r x)) r := by
  have hh := half_pos hr
  have hp := sub_pos.mpr (half_lt_self hr)
  let w := (groupHeat hu).T (r/2) x
  have hw : w ∈ U.generatorDomain := (smooth_heat hu hh x).mem
  have hd := ((groupHeat hu).derivative w hw _ (Set.mem_Ici.mpr hp.le)).hasDerivAt
    (Ici_mem_nhds hp)
  have hd' := hd.scomp r ((hasDerivAt_id' r).sub_const (r/2))
  rw [one_smul, ← (heat_preserves_energy hu hp.le hw).2] at hd'
  have he (s : ℝ) (h : r/2 < s) : (groupHeat hu).T (s-r/2) w = (groupHeat hu).T s x := by
    rw [show w = _ from rfl, ← (groupHeat hu).add _ _ (sub_pos.mpr h).le hh.le,
      sub_add_cancel]
  rw [he r (half_lt_self hr)] at hd'
  exact hd'.congr_of_eventuallyEq ((lt_mem_nhds (half_lt_self hr)).mono fun s h => (he s h).symm)

include hs in
theorem dilation_heat_derivative (hr : 0 < r) (hd : HasDerivAt (fun s => V.U s x) y 0) :
    HasDerivAt (fun s => V.U s ((groupHeat hu).T r x))
      ((groupHeat hu).T r y + r • (-energy U ((groupHeat hu).T r x))) 0 := by
  have he : HasDerivAt (fun s => Real.exp s * r) r 0 := by
    simpa using (Real.hasDerivAt_exp 0).mul_const r
  have ht₀ : Tendsto (fun s => Real.exp s * r) (𝓝[≠] 0) (𝓝 r) := by
    simpa only [Real.exp_zero, one_mul] using he.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have ht := tendsto_heat_apply hu hr.le ht₀ (Eventually.of_forall fun s =>
      (mul_pos (Real.exp_pos s) hr).le) hd.tendsto_slope_zero
  have h₁ : HasDerivAt (fun s => (groupHeat hu).T (Real.exp s * r) x)
      (r • (-energy U ((groupHeat hu).T r x))) 0 := by
    have h := heat_derivative hu hr x
    have h' : HasDerivAt (fun u => (groupHeat hu).T u x)
        (-energy U ((groupHeat hu).T r x)) (Real.exp 0 * r) := by simpa using h
    exact h'.scomp 0 he
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (ht.add h₁.tendsto_slope_zero).congr' (Eventually.of_forall fun t => ?_)
  simp only [zero_add, scale_heat_action hu hs hr.le, V.zero, one_apply_eq_self,
    Real.exp_zero, one_mul, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

end UniqueCFT.Magnetic
end
