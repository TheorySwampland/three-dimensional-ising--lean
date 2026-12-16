module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Transport of information modulo null sets. The measurable structures
are kept on the original sample space. Only an individual event or
observable needs a representative in the smaller record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

variable {α : Type*} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    {φ : α → α}
    {E : Type*} [TopologicalSpace E] [Nonempty E] [IsCompletelyMetrizableSpace E]

def Adapted (μ : Measure α) (m n : MeasurableSpace α) (φ : α → α) : Prop :=
  ∀ s : Set α, MeasurableSet[n] s → ∃ t, MeasurableSet[m] t ∧ φ ⁻¹' s =ᵐ[μ] t

theorem adapted_limit {f : ℕ → α → E} {g : α → E}
    (hf : ∀ j, AEStronglyMeasurable[m] (f j) μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    AEStronglyMeasurable[m] g μ := by
  let F j := (hf j).mk (f j)
  have hm (j : ℕ) : StronglyMeasurable[m] (F j) := (hf j).stronglyMeasurable_mk
  refine ⟨fun x => limUnder atTop (F · x), @StronglyMeasurable.limUnder ℕ α E m _ _ atTop _ F _ _ hm,?_⟩
  filter_upwards [hl,ae_all_iff.mpr (fun j => (hf j).ae_eq_mk)] with x hx he
  exact (hx.congr (fun j => he j)).limUnder_eq.symm

theorem Adapted.strong (h : Adapted μ m n φ) {f : α → E} (hf : StronglyMeasurable[n] f) :
    AEStronglyMeasurable[m] (f ∘ φ) μ := by
  classical
  induction f,hf using StronglyMeasurable.induction' with
  | const _ => exact ⟨_,stronglyMeasurable_const,EventuallyEq.rfl⟩
  | @pcw f g s _ _ hs hf hg =>
    obtain ⟨t,ht,he⟩ := h s hs
    refine ⟨t.piecewise (hf.mk _) (hg.mk _),
      hf.stronglyMeasurable_mk.piecewise ht hg.stronglyMeasurable_mk,?_⟩
    filter_upwards [he,hf.ae_eq_mk,hg.ae_eq_mk] with x hx h₁ h₂
    have he' : φ x ∈ s ↔ x ∈ t := hx
    by_cases hm : φ x ∈ s
    · rw [Function.comp_apply,piecewise_eq_of_mem _ _ _ hm,
        piecewise_eq_of_mem _ _ _ (he'.mp hm)]
      exact h₁
    rw [Function.comp_apply,piecewise_eq_of_notMem _ _ _ hm,
      piecewise_eq_of_notMem _ _ _ (mt he'.mpr hm)]
    exact h₂
  | @lim u g _ _ ih hl => exact adapted_limit ih (Eventually.of_forall (fun x => hl (φ x)))

theorem Adapted.pull (h : Adapted μ m n φ) (hp : MeasurePreserving φ μ μ)
    {f : α → E} (hf : AEStronglyMeasurable[n] f μ) :
    AEStronglyMeasurable[m] (f ∘ φ) μ :=
  (h.strong hf.stronglyMeasurable_mk).congr (hp.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk.symm)

end UniqueCFT.Entropy.Planar
end
