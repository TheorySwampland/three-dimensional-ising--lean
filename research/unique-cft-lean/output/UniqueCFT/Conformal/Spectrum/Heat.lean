module

public import UniqueCFT.Conformal.Spectrum.Axis
public import UniqueCFT.Conformal.Domain.Heat
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Restricting the analytic continuation to positive imaginary time
gives heat evolution. Its derivative at zero on the Stone domain follows
by a one-sided limit from the open half-plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Diamond.Domain Complex Set Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} (hU : PositiveSpectrum U)

theorem continuation_derivative {x : E} (hx : x ∈ U.generatorDomain) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w => continuation hU w x)
      (I • continuation hU z (energy U x)) z := by
  let F := fun w => continuation hU w x
  have hd : HasDerivAt F (deriv F z) z :=
    ((continuation_holomorphic hU x).differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hz)).hasDerivAt
  have hs : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
    simpa using (ofRealCLM.hasDerivAt (x := 0)).const_add z
  have h₁ : HasDerivAt (fun t : ℝ => F (z + t)) (deriv F z) 0 := by
    have hh : HasDerivAt F (deriv F z) (z + ((0 : ℝ) : ℂ)) := by simpa using hd
    simpa only [Function.comp_def, one_smul] using hh.scomp (h := fun t : ℝ => z + (t : ℂ)) 0 hs
  have h₂ := (continuation hU z).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt 0
    (hasDerivAt_energy U hx)
  change HasDerivAt (fun t => continuation hU z (U.U t x))
    (continuation hU z (I • energy U x)) 0 at h₂
  rw [map_smul] at h₂
  have he : deriv F z = I • continuation hU z (energy U x) := by
    simp only [F, continuation_add_real hU hz.le] at h₁
    exact h₁.unique h₂
  rwa [he] at hd

theorem vertical_cont (x : E) :
    ContinuousOn (fun t => continuation hU (vertical t) x) (Ici 0) :=
  (continuation_continuous hU x).comp
    (continuous_ofReal.mul continuous_const).continuousOn
    (fun _ ht => by simpa using ht)

theorem vertical_derivative {x : E} (hx : x ∈ U.generatorDomain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => continuation hU (vertical s) x)
      (-(continuation hU (vertical t) (energy U x))) t := by
  have hv : HasDerivAt vertical I t := by
    simpa [vertical] using! (ofRealCLM.hasDerivAt (x := t)).mul_const I
  have hz : 0 < (vertical t).im := by simpa using ht
  simpa only [Function.comp_def, smul_smul, I_mul_I, neg_smul, one_smul] using
    (continuation_derivative hU hx hz).scomp t hv

theorem vertical_derivativeWithin {x : E} (hx : x ∈ U.generatorDomain)
    (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s => continuation hU (vertical s) x)
      (-(continuation hU (vertical t) (energy U x))) (Ici 0) t := by
  rcases (show 0 ≤ t from ht).eq_or_lt with h | h
  · subst t
    have hv (y : E) : ContinuousWithinAt (fun s => continuation hU (vertical s) y)
        (Ioi 0) 0 :=
      (vertical_cont hU y 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun s hs => (vertical_derivative hU hx hs).differentiableAt.differentiableWithinAt)
      (hv x) self_mem_nhdsWithin
    refine ((hv (energy U x)).tendsto.neg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (vertical_derivative hU hx hs).deriv.symm
  · exact (vertical_derivative hU hx h).hasDerivWithinAt

/-- The contraction heat semigroup paired with the original real group. -/
def groupHeat : Heat U where
  T t := (continuation hU (vertical t)).restrictScalars ℝ
  zero x := by
    change continuation hU (vertical 0) x = x
    simpa [vertical] using continuation_zero hU x
  add s t hs ht x := by
    change continuation hU (vertical (s+t)) x =
      continuation hU (vertical s) (continuation hU (vertical t) x)
    rw [show vertical (s+t) = vertical s + vertical t by simp [vertical, add_mul]]
    exact continuation_add hU (by simpa using hs) (by simpa using ht) x
  contract t _ x := continuation_contract hU _ x
  commute t ht s x := continuation_commute hU (z := vertical t) (by simpa using ht) s x
  derivative x hx t ht := vertical_derivativeWithin hU hx t ht

/-- This implication uses only the heat interface and the sign convention
of its derivative. -/
theorem energy_nonneg_of_heat (S : Heat U) {x : E} (hx : x ∈ U.generatorDomain) :
    0 ≤ (⟪x, energy U x⟫_ℂ).re := by
  have hmono : AntitoneOn (fun t => ‖S.T t x‖^2) (Ici (0 : ℝ)) := by
    intro s hs t _ hst
    have h : S.T t x = S.T (t-s) (S.T s x) := by
      rw [← S.add _ _ (sub_nonneg.mpr hst) hs, sub_add_cancel]
    simp only [h]
    exact pow_le_pow_left₀ (norm_nonneg _) (S.contract _ (sub_nonneg.mpr hst) _) _
  have h := hmono.derivWithin_nonpos (x := 0)
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hd := HasDerivWithinAt.norm_sq (F := E) (S.derivative x hx 0 (mem_Ici.mpr le_rfl))
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl)), S.zero, S.zero,
    inner_neg_right, real_inner_eq_re_inner ℂ] at h
  change 2 * (-(⟪x,energy U x⟫_ℂ).re) ≤ 0 at h
  linarith

end UniqueCFT.GNS.Spectrum
end
