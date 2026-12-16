module

public import UniqueCFT.Conformal.Domain.SliceAction
public import UniqueCFT.Conformal.Domain.SharpCommutator
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Moving the time argument of a compact family of spatial tests.
After the real translation is absorbed into the integration variable,
only the spatial test parameter is differentiated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic

open MeasureTheory Filter Set GNS.Spectrum
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {hU : PositiveSpectrum U} {A B : ℝ → E → E}
    {x : E}

def shifted (U : OneParameterUnitaryGroup E) (A : ℝ → E → E) (x : E) (r s : ℝ) :=
  U.U s (A (s-r) (U.U (-s) x))

theorem shifted_zero (U : OneParameterUnitaryGroup E) (A : ℝ → E → E) (x : E) :
    shifted U A x 0 = evolved U A x := by
  ext s
  rw [shifted, sub_zero, evolved]

private theorem group_comp (U : OneParameterUnitaryGroup E) (r s : ℝ) (x : E) :
    U.U r (U.U s x) = U.U (r+s) x := by
  rw [← ContinuousLinearMap.comp_apply, U.add]

theorem shifted_eq (U : OneParameterUnitaryGroup E) (A : ℝ → E → E) (x : E) (r : ℝ) :
    shifted U A x r = fun s => U.U r (evolved U A (U.U (-r) x) (s-r)) := by
  ext s
  rw [shifted, evolved, group_comp, group_comp, add_sub_cancel,
    show -(s-r) + -r = -s by ring]

namespace Slice

variable (F : Slice hU A)

include F in
theorem integrable_shift (hx : x ∈ core (groupHeat hU)) (r : ℝ) :
    Integrable (shifted U A x r) := by
  rw [shifted_eq]
  exact (U.U r).integrable_comp ((F.integrable (translate_core hx (-r))).comp_sub_right r)

include F in
theorem orbit_smear (hx : x ∈ core (groupHeat hU)) :
    orbit U (smear U A) x = fun r => ∫ s, shifted U A x r s := by
  funext r
  rw [orbit, smear, shifted_eq,
    (U.U r).integral_comp_comm ((F.integrable (translate_core hx (-r))).comp_sub_right r),
    integral_sub_right_eq_self]

include F in
theorem dominated_shift (hx : x ∈ core (groupHeat hU)) :
    ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ s r : ℝ, r ∈ Ioo (-1 : ℝ) 1 → ‖shifted U A x r s‖ ≤ b s := by
  obtain ⟨t, ht, y, rfl⟩ := small_time hx
  let C := F.constant * t^(-F.exponent) * ‖y‖
  let D := Icc (-(F.radius+1)) (F.radius+1)
  refine ⟨D.indicator (fun _ => C), (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne)), ?_⟩
  intro s r hr
  rw [shifted, norm_orbit]
  by_cases hs : s ∈ D
  · rw [indicator_of_mem hs, ← (groupHeat hU).commute t ht.1.le]
    simpa only [C, norm_orbit] using F.bound (s-r) t ht (U.U (-s) y)
  · have hsr : F.radius < |s-r| := by
      by_contra! h
      apply hs
      rw [abs_le] at h
      constructor <;> linarith [h.1,h.2,hr.1,hr.2]
    rw [indicator_of_notMem hs, F.support _ hsr _ (translate_core (mem_core _ ht.1 _) _),
      norm_zero]

variable (G : Slice hU B)
    (hd : ∀ s : ℝ, ∀ z ∈ core (groupHeat hU), HasDerivAt (fun u => A u z) (B s z) s)

include F G hd in
theorem derivative (hx : x ∈ core (groupHeat hU)) :
    HasDerivAt (orbit U (smear U A) x) (-smear U B x) 0 := by
  rw [F.orbit_smear hx]
  obtain ⟨b, hb, hbound⟩ := G.dominated_shift hx
  have hd' (s r : ℝ) : HasDerivAt (fun u => shifted U A x u s) (-shifted U B x r s) r := by
    have he := (hd (s-r) _ (translate_core hx (-s))).scomp (h := fun u => s-u) r
      ((hasDerivAt_id' r).const_sub s)
    have ht := (U.U s).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt r he
    simpa only [Function.comp_def, neg_smul, one_smul, map_neg, shifted,
      ContinuousLinearMap.coe_restrictScalars] using! ht
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := shifted U A x) (F' := fun r s => -shifted U B x r s)
    (Ioo_mem_nhds (neg_lt_zero.mpr (one_pos : (0 : ℝ) < 1)) one_pos)
    (Eventually.of_forall fun r => (F.integrable_shift hx r).aestronglyMeasurable)
    (F.integrable_shift hx 0) (G.integrable_shift hx 0).neg.aestronglyMeasurable
    (Eventually.of_forall fun s r hr => (norm_neg _).le.trans (hbound s r hr))
    hb (Eventually.of_forall fun s r _ => hd' s r)
  simpa only [integral_neg, shifted_zero, smear] using h.2

def motion (F : Slice hU A) (G : Slice hU B)
    (hd : ∀ s : ℝ, ∀ z ∈ core (groupHeat hU), HasDerivAt (fun u => A u z) (B s z) s) :
    MotionBound hU (smear U A) where
  exponent := G.seed.exponent
  constant := G.seed.constant
  subcritical := G.seed.subcritical
  nonneg := G.seed.nonneg
  velocity := fun x => -smear U B x
  derivative _ hx := F.derivative G hd hx
  bound t ht x := by rw [norm_neg]; exact G.seed.bound t ht x

end Slice
end UniqueCFT.Diamond.Domain.Magnetic
end
