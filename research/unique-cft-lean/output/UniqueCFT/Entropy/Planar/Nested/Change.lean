module

public import UniqueCFT.Entropy.Contact.SeamWeight
public import UniqueCFT.Entropy.Planar.Corner

/-! The change from one reference correction to a smaller update is a
surjective local multiplier. Exterior factors cancel in the fixed-vector
equation and are never inserted into the local algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter
variable {α : Type*} {m V F H C E I G : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [Fact (m ≤ m₀)] {q p : α → ℝ}

theorem Correction.mean_positive (hp : Correction m E μ p) (hv : V ≤ m) :
    ∃ l : ℝ, 0 < l ∧ ∀ᵐ ω ∂μ, l ≤ μ[p|V] ω := by
  have hm : m ≤ m₀ := Fact.out
  obtain ⟨K,hK,hb⟩ := hp.bound
  have hl := condExp_mono (m := V) (integrable_const (1/K)) (hp.record.integrable hm)
    (hb.mono fun _ h => h.1)
  rw [condExp_const (hv.trans hm)] at hl
  exact ⟨_,one_div_pos.mpr hK,hl⟩

theorem Correction.mean_surjective (hp : Correction m E μ p) (hv : V ≤ m) :
    Function.Surjective ((hp.record.cond V).root.mono hv).op := by
  obtain ⟨l,hl,h⟩ := hp.mean_positive hv
  have hf : RecordBound μ m (fun ω => (Real.sqrt (μ[p|V] ω))⁻¹) := by
    refine ⟨((hp.record.cond V).root.mono hv).measurable.inv₀,(Real.sqrt l)⁻¹,?_⟩
    filter_upwards [h] with ω hω
    rw [abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (μ[p|V] ω))⁻¹),← one_div,← one_div]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hl) (Real.sqrt_le_sqrt hω)
  intro x
  refine ⟨hf.op x,eq_of_ae ?_⟩
  filter_upwards [((hp.record.cond V).root.mono hv).op_ae (hf.op x),hf.op_ae x,h] with ω h₁ h₂ hω
  simp only [h₁,h₂,Complex.ofReal_inv]
  exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hl.trans_le hω)).ne') _

theorem NestedRecords.local_change (h : NestedRecords μ m V F H C E I G)
    (hq : Correction m F μ q) (hp : Correction m E μ p)
    (hr : Reference μ V F H q) (hs : Reference μ C E I p) :
    ∃ D ∈ hq.stage V, Function.Surjective D ∧ ∀ x : Space m μ,
      AEStronglyMeasurable[E] (hq.inverse.op x).val μ ↔ hp.op (D x) = D x := by
  let d := (hp.record.cond V).root
  refine ⟨(d.mono h.window).op,hq.reading_mem ⟨_,_,d.measurable,rfl⟩,
    hp.mean_surjective h.window,?_⟩
  intro x
  have he : AEStronglyMeasurable[E] (hq.inverse.op x).val μ ↔ OutsideVector E q x :=
    ⟨fun h => h.congr (hq.inverse.op_ae x),fun h => h.congr (hq.inverse.op_ae x).symm⟩
  obtain ⟨K,hK,hb⟩ := hq.bound
  refine he.trans ((h.outside_iff hq.record hp.record
    ⟨_,one_div_pos.mpr hK,hb.mono fun _ h => h.1⟩ hp.positive hr hs x).trans (hp.fixed _).symm)

end UniqueCFT.Entropy.Planar
end
