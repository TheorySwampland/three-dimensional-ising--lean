module

public import UniqueCFT.Entropy.Loop.Turn.AreaCore
public import UniqueCFT.Entropy.Loop.Turn.Boundary

/-! Change the swept shell integral to a time integral with horizontal
sections. Uniform bounds give integrability for every interior time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set Real MeasureTheory

variable {R δ : ℝ}

theorem Range.area (h : Range R δ) {V : ℝ → ℝ → ℝ}
    (hv : Measurable (Function.uncurry V))
    (hd : ∀ x ∈ Ioo 0 (64*R), ∀ t ∈ Icc 0 δ,
      HasDerivAt (fun r => roof R r x) (V t x) t)
    (hb : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 δ, ∀ x ∈ Ioo 0 (64*R), V t x ∈ Icc 0 C)
    {g : ℂ → ℝ} (hg : Measurable g) (hg' : ∃ K, ∀ z, |g z| ≤ K) :
    (∀ t ∈ Ioo 0 δ,
      IntegrableOn (fun x => V t x * g (mark x (roof R t x))) (Ioo 0 (64*R))) ∧
    IntegrableOn (fun t => ∫ x in Ioo 0 (64*R), V t x * g (mark x (roof R t x)))
      (Ioo 0 δ) ∧
    (∫ z in shell R δ, g z) =
      ∫ t in Ioo 0 δ, ∫ x in Ioo 0 (64*R), V t x * g (mark x (roof R t x)) := by
  obtain ⟨C,hC,hV⟩ := hb
  obtain ⟨K,hK⟩ := hg'
  let F : ℝ × ℝ → ℝ := fun p => V p.1 p.2 * g (mark p.2 (roof R p.1 p.2))
  have hm : Measurable F :=
    hv.mul (hg.comp (Complex.measurableEquivRealProd.symm.measurable.comp
      (measurable_snd.neg.prodMk (roof_measurable R).neg)))
  have hu : ∀ t ∈ Ioo 0 δ, ∀ x ∈ Ioo 0 (64*R), ‖F (t,x)‖ ≤ C*K := by
    intro t ht x hx
    obtain ⟨hl,hr⟩ := hV t (Ioo_subset_Icc_self ht) x hx
    change ‖V t x * g (mark x (roof R t x))‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hl]
    exact mul_le_mul hr (hK _) (abs_nonneg _) hC
  have hj : Integrable F ((volume.restrict (Ioo 0 δ)).prod (volume.restrict (Ioo 0 (64*R)))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (C*K) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p ht hx
    exact hu _ ht _ hx
  refine ⟨fun t ht => ?_,hj.integral_prod_left,?_⟩
  · exact Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id')).aestronglyMeasurable
      (C*K) (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact hu t ht x hx)
  have : IsFiniteMeasure (volume.restrict (shell R δ)) :=
    isFiniteMeasure_restrict.mpr h.shell_window.bounded.measure_lt_top.ne
  have hi : IntegrableOn g (shell R δ) :=
    Integrable.of_bound hg.aestronglyMeasurable K (.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hK z)
  refine (shell_slice h.shell_window hi).trans ((Eq.trans ?_
    (integral_prod_symm F hj).symm).trans (integral_prod F hj))
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  exact h.vertical hx (hd x hx) (fun t ht => (hV t ht x hx).1) g

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
