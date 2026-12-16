module

public import UniqueCFT.Analysis.Rigidity.Profile.Cutoff
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! Dilation differences have uniform compact support away from zero
on every bounded logarithmic interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Set Metric Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ ρ : Profile.Vector → ℝ} {g : Profile.Vector → E} {R L s : ℝ}

def annulus (χ : Profile.Vector → ℝ) (g : Profile.Vector → E) (s : ℝ) :=
  ∫ z, (χ (exp (-s) • z) - χ z) • g z

namespace Annulus

def band (R L : ℝ) : Set Profile.Vector :=
  closedBall 0 (R*exp L) ∩ {z | exp (-L) ≤ ‖z‖}

theorem compact (R L : ℝ) : IsCompact (band R L) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

omit [NormedSpace ℝ E] in
theorem continuous (hg : ContinuousOn g {z | z ≠ 0}) (R L : ℝ) :
    ContinuousOn g (band R L) :=
  hg.mono fun _ hz => ne_of_apply_ne norm (by
    rw [norm_zero]
    exact (lt_of_lt_of_le (exp_pos _) hz.2).ne')

theorem outside (hχ : Profile.Cutoff χ R) (hs : s ∈ Icc (-L) L) (z : Profile.Vector)
    (hz : z ∉ band R L) : χ (exp (-s) • z) = χ z := by
  have hL : 0 ≤ L := by linarith only [hs.1,hs.2]
  rw [Real.exp_neg]
  by_cases hi : ‖z‖ ≤ exp (-L)
  · rw [hχ.near (exp_pos s) (hi.trans (exp_le_exp.mpr hs.1)),
      hχ.one _ (hi.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hL)))]
  have hu : R*exp L < ‖z‖ := by
    by_contra! hn
    exact hz ⟨mem_closedBall.mpr (by rwa [dist_zero_right]),(not_le.mp hi).le⟩
  have hR := zero_le_one.trans hχ.radius
  rw [hχ.far (exp_pos s) ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs.2) hR).trans_lt hu),
    hχ.zero _ ((le_mul_of_one_le_right hR (one_le_exp_iff.mpr hL)).trans_lt hu)]

theorem integrable (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0}) (L s : ℝ) :
    IntegrableOn (fun z => (χ (exp (-s) • z) - χ z) • g z) (band R L) := by
  have hc : Continuous (fun z : Profile.Vector => χ (exp (-s) • z) - χ z) :=
    (hχ.smooth.continuous.comp (show Continuous (fun z : Profile.Vector => exp (-s) • z) by fun_prop)).sub hχ.smooth.continuous
  exact (hc.continuousOn.smul (continuous hg _ _)).integrableOn_compact (compact _ _)

theorem restrict (hχ : Profile.Cutoff χ R) (g : Profile.Vector → E) (hs : s ∈ Icc (-L) L) :
    (∫ z in band R L, (χ (exp (-s) • z) - χ z) • g z) = annulus χ g s :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [outside hχ hs z hz,sub_self,zero_smul]

end Annulus

theorem annulus_integrable (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0}) (s : ℝ) :
    Integrable (fun z => (χ (exp (-s) • z) - χ z) • g z) := by
  have hs : s ∈ Icc (-|s|) |s| := ⟨neg_abs_le s,le_abs_self s⟩
  refine (Annulus.integrable hχ hg |s| s).integrable_of_forall_notMem_eq_zero fun z hz => ?_
  rw [Annulus.outside hχ hs z hz,sub_self,zero_smul]

theorem exterior_integrable (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (hρ : Continuous ρ) (h0 : ρ 0 = 0) (s : ℝ) :
    IntegrableOn (fun z => χ (exp (-s) • z) • g z) {z | 1 ≤ ρ z} := by
  have hs : IsClosed {z | 1 ≤ ρ z} := isClosed_le continuous_const hρ
  have hk := (isCompact_closedBall (0 : Profile.Vector) (R*exp s)).inter_right hs
  have hc : Continuous (fun z : Profile.Vector => χ (exp (-s) • z)) :=
    hχ.smooth.continuous.comp (show Continuous (fun z : Profile.Vector => exp (-s) • z) by fun_prop)
  have hu : ContinuousOn g (closedBall 0 (R*exp s) ∩ {z | 1 ≤ ρ z}) := by
    apply hg.mono
    rintro z ⟨_,hz⟩ rfl
    exact not_le.mpr (h0.trans_lt zero_lt_one) hz
  refine ((hc.continuousOn.smul hu).integrableOn_compact hk).of_forall_sdiff_eq_zero
    hs.measurableSet fun z hz => ?_
  have hh : R*exp s < ‖z‖ := by
    by_contra! hn
    exact hz.2 ⟨mem_closedBall.mpr (by rwa [dist_zero_right]),hz.1⟩
  change χ (exp (-s) • z) • g z = 0
  rw [exp_neg,hχ.far (exp_pos _) hh,zero_smul]

theorem annulus_eq_sub (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (hρ : Continuous ρ) (h0 : ρ 0 = 0) (hle : ∀ z, ‖z‖ ≤ ρ z) (hs : 0 ≤ s) :
    annulus χ g s = (∫ z in {z | 1 ≤ ρ z}, χ (exp (-s) • z) • g z) -
      (∫ z in {z | 1 ≤ ρ z}, χ z • g z) := by
  have h₀ : IntegrableOn (fun z => χ z • g z) {z | 1 ≤ ρ z} := by
    simpa only [neg_zero,exp_zero,one_smul] using exterior_integrable hχ hg hρ h0 0
  rw [← integral_sub (exterior_integrable hχ hg hρ h0 s) h₀]
  simp_rw [← sub_smul]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have ht : ‖z‖ ≤ 1 := (hle z).trans (lt_of_not_ge hz).le
  rw [exp_neg,hχ.near (exp_pos _) (ht.trans (one_le_exp_iff.mpr hs)),
    hχ.one _ ht,sub_self,zero_smul]

end UniqueCFT.Rigidity.Ward
end
