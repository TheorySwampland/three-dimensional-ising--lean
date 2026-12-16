module

public import UniqueCFT.Lattice.Report.Null.Region

/-! Finite observations outside a fixed set separate the conditional
means on the whole exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory Instrument Filter
open scoped Classical Topology

variable {I A : Type} [MeasurableSpace A]
    {S : Finset I} {μ : Measure (I → A)} [IsFiniteMeasure μ] {f g : (I → A) → ℝ}

theorem separate (E : Outside S) (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ O : Finset I, Disjoint O S → ∀ u : (I → A) → ℝ, Reads O u →
      (∫ x, u x * f x ∂μ) = ∫ x, u x * g x ∂μ) :
    μ[f | cylinderEvents {i | i ∉ S}] =ᵐ[μ] μ[g | cylinderEvents {i | i ∉ S}] := by
  have he (n) : μ[f | E.filtration A n] =ᵐ[μ] μ[g | E.filtration A n] := by
    have hn := (E.filtration A).le n
    refine ae_eq_condExp_of_forall_setIntegral_eq hn hg
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro D hD _
    rw [setIntegral_condExp hn hf hD]
    have hu : Reads (E.cells n) (D.indicator fun _ => (1:ℝ)) := by
      change MeasurableSet[cylinderEvents (E.cells n : Set I)] D at hD
      rw [cylinderEvents_finset] at hD
      obtain ⟨T,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hD
      intro x y hxy
      have he : (E.cells n).restrict x = (E.cells n).restrict y :=
        funext fun i => hxy i.val i.property
      simp only [Set.indicator,Set.mem_preimage,he]
    have hx := h _ (E.avoids n) _ hu
    have hm : MeasurableSet D := hn _ hD
    simpa only [← Set.indicator_mul_left,one_mul,integral_indicator hm] using hx
  have hf' := tendsto_ae_condExp (μ := μ) (ℱ := E.filtration A) f
  have hg' := tendsto_ae_condExp (μ := μ) (ℱ := E.filtration A) g
  rw [E.sup_filtration] at hf' hg'
  filter_upwards [hf',hg',ae_all_iff.mpr he] with x hx hy hz
  exact tendsto_nhds_unique (hx.congr hz) hy

end UniqueCFT.Report.Null
end
