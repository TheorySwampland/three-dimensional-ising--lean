module

public import UniqueCFT.Analysis.Modular.Analytic.Strong
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A strip of contractions

The real boundary of a half-sided modular inclusion has a missing point.
Working with a parameterized closed-side domain allows the same
estimates for this case and for ordinary positive-energy translations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Borchers

open Complex Filter Topology
open scoped Real

abbrev interior := {z : ℂ | 0 < z.im ∧ z.im < Real.pi}
abbrev strip := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi}
abbrev punctured := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi ∧ z ≠ 0}

theorem interior_open : IsOpen interior :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

theorem interior_le : interior ⊆ punctured := by
  intro z hz
  exact ⟨hz.1.le, hz.2.le, fun he => hz.1.ne (by rw [he, zero_im])⟩

theorem punctured_le : punctured ⊆ strip := fun _ hz => ⟨hz.1, hz.2.1⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A holomorphic operator family with a strong boundary value in D. -/
structure Family (V : ℂ → E →L[ℂ] E) (D : Set ℂ) : Prop where
  hol : ∀ x, DifferentiableOn ℂ (fun z => V z x) interior
  cont : ∀ x, ContinuousOn (fun z => V z x) D
  bound : ∀ z ∈ D, ∀ x, ‖V z x‖ ≤ ‖x‖

namespace Family

variable {V : ℂ → E →L[ℂ] E} {D : Set ℂ} (h : Family V D)
include h

theorem restrict {D' : Set ℂ} (hd : D' ⊆ D) : Family V D' :=
  ⟨h.hol, fun x => (h.cont x).mono hd, fun z hz => h.bound z (hd hz)⟩

/-- Strong continuity also holds for a moving vector. -/
theorem tendsto_apply {z : ℂ} {l : Filter ℂ} (hl : l ≤ 𝓝[D] z) (hz : z ∈ D)
    {u : ℂ → E} {x : E} (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun w => V w (u w)) l (𝓝 (V z x)) := by
  have ht : Tendsto (fun w => V w (u w - x)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp hu)
    filter_upwards [show D ∈ l from hl self_mem_nhdsWithin] with w hw
    exact h.bound w hw _
  simpa only [map_sub, sub_add_cancel, zero_add] using
    ht.add ((h.cont x z hz).mono_left hl)

theorem continuous_apply {u : ℂ → E} (hu : ContinuousOn u D) :
    ContinuousOn (fun z => V z (u z)) D :=
  fun z hz => h.tendsto_apply le_rfl hz (hu z hz)

/-- The product rule only needs strong analytic dependence and a
uniform bound on the operators. -/
theorem differentiable_apply (hd : interior ⊆ D) {u : ℂ → E}
    (hu : DifferentiableOn ℂ u interior) :
    DifferentiableOn ℂ (fun z => V z (u z)) interior := by
  intro z hz
  have hm := interior_open.mem_nhds hz
  have hl : 𝓝[≠] z ≤ 𝓝[D] z := by
    rw [nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset hm hd)]
    exact nhdsWithin_le_nhds
  have ht := h.tendsto_apply hl (hd hz)
    ((hu z hz).differentiableAt hm).hasDerivAt.tendsto_slope
  have hs := ((h.hol (u z) z hz).differentiableAt hm).hasDerivAt.tendsto_slope
  refine (hasDerivAt_iff_tendsto_slope.mpr
    ((ht.add hs).congr' ?_)).differentiableAt.differentiableWithinAt
  refine .of_forall fun w => ?_
  simp only [slope_def_module, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

end Family
end UniqueCFT.Modular.Borchers
end
