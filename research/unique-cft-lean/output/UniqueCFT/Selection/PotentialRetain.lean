module

public import UniqueCFT.Selection.PotentialCoverage

/-! Average the surviving portion of a straight arm. The result
includes both the retained angular cutoff and the amount reserved
to pay for the isolated-wedge estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real Entropy.Sweep.Inner

def outside (β θ : ℝ) := if β/2 < θ then (1:ℝ) else 0

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {Z ϑ : X → ℝ} {p ε d : ℝ}

theorem kept_eq (p ε θ u : ℝ) : kept p ε θ u = workDensity p u * outside (ε*u) θ := by
  unfold kept outside
  split <;> simp

omit [SFinite μ] in
theorem kept_fubini (hp : 0 < p) (hp' : p < 1) (ε : ℝ)
    (hm : Measurable Z) (ht : Measurable ϑ) (hi : Integrable Z μ) (hn : ∀ᵐ z ∂μ, 0 ≤ Z z) :
    Integrable (Function.uncurry (fun u z => kept p ε (ϑ z) u * Z z))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod μ) := by
  have hw : Integrable (workDensity p) (volume.restrict (Ioc (0:ℝ) 1)) := workDensity.finite hp
  have he : ∀ᵐ u ∂volume.restrict (Ioc (0:ℝ) 1), u ∈ Ioc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  apply (hw.mul_prod hi).mono_nonneg
    ((kept_measurable p ε (ht.comp measurable_snd) measurable_fst).mul
      (hm.comp measurable_snd)).aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae hn] with z hz hu
    exact mul_nonneg (kept_bounds hp hp' ε _ hz.1.le).1 hu
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae hn] with z hz hu
  exact mul_le_mul_of_nonneg_right (kept_bounds hp hp' ε _ hz.1.le).2 hu

theorem retained_average (hp : 0 < p) (hp' : p < 1) (he : 0 < ε)
    (hm : Measurable Z) (ht : Measurable ϑ) (hi : Integrable Z μ)
    (hn : ∀ᵐ z ∂μ, 0 < ϑ z ∧ 0 ≤ Z z)
    (hr : Integrable (fun z => retainedCut p ε d (ϑ z) * Z z) μ)
    (hc : Integrable (fun z => capWeight p ε (ϑ z) * Z z) μ) :
    IntegrableOn (fun u => workDensity p u * ∫ z, outside (ε*u) (ϑ z) * Z z ∂μ) (Ioc 0 1) ∧
    (∫ z, retainedCut p ε d (ϑ z) * Z z ∂μ) +
      (d-p) * (∫ z, capWeight p ε (ϑ z) * Z z ∂μ) ≤
    ∫ u in Ioc 0 1, workDensity p u * ∫ z, outside (ε*u) (ϑ z) * Z z ∂μ := by
  have hj := kept_fubini hp hp' ε hm ht hi (hn.mono fun _ hz => hz.2)
  have hx (u : ℝ) : workDensity p u * (∫ z, outside (ε*u) (ϑ z) * Z z ∂μ) =
      ∫ z, kept p ε (ϑ z) u * Z z ∂μ := by
    simp only [kept_eq,mul_assoc,integral_const_mul]
  simp_rw [hx]
  refine ⟨hj.integral_prod_left,?_⟩
  rw [integral_integral_swap hj,←integral_const_mul,←integral_add hr (hc.const_mul _)]
  apply integral_mono_ae (hr.add (hc.const_mul _)) hj.integral_prod_right
  filter_upwards [hn] with z hz
  dsimp only [Function.uncurry,Pi.add_apply]
  rw [integral_mul_const, ←mul_assoc, ←add_mul]
  exact mul_le_mul_of_nonneg_right (kept_reserve hp hp' he hz.1 d) hz.2

end UniqueCFT.Selection
end
