module

public import UniqueCFT.Selection.Loop.Splice.Mean
public import UniqueCFT.Entropy.Repair.Join.Payment
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith

/-! Changing the active coordinate between the two physical
radii preserves area, hence the same density works at all joins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Join

open MeasureTheory Set Filter Real Entropy Entropy.Repair Entropy.Repair.Join AngularProbe
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}
    {D : ℝ} (j : Link)

theorem preserve : MeasurePreserving j.normalized volume volume := by
  have hh : MeasurePreserving (fun z : ℝ × ℝ => (z.1,z.1-z.2)) volume volume := by
    have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
    let f := Prod.map (id : ℝ → ℝ) (Neg.neg : ℝ → ℝ)
    have hm : MeasurePreserving f volume volume := by
      refine ⟨measurable_id.prodMap hn.measurable,?_⟩
      change Measure.map f ((volume : Measure ℝ).prod volume) = (volume : Measure ℝ).prod volume
      unfold f
      rw [← Measure.map_prod_map _ _ measurable_id hn.measurable,Measure.map_id,hn.map_eq]
    have he : MeasurePreserving (fun z : ℝ × ℝ => (z.1,z.1+z.2)) volume volume :=
      measurePreserving_prod_add (volume : Measure ℝ) volume
    simp only [sub_eq_add_neg]
    exact he.comp hm
  unfold Link.normalized
  cases j.role <;> first | exact hh | exact MeasurePreserving.id volume

theorem density (hd : Splice.Density Q D) (u : ℝ) :
    Measure.map (j.normalized ∘ Splice.physical u) (testedRadii P.a P.b Q.φ Q.χ u) ≤
      ENNReal.ofReal D • volume := by
  have hm := Measure.map_mono (hd u) (preserve j).measurable
  rw [Measure.map_map (preserve j).measurable (Splice.measurable_physical _),
    Measure.map_smul _ (preserve j).measurable.aemeasurable,(preserve j).map_eq] at hm
  exact hm

omit [MeasurableSpace Ω] in
theorem inside {u : ℝ} {z : Sample Ω} (h : LoopRange (Splice.centered u z.1)) :
    j.normalized (Splice.physical u z.1) ∈ Repair.Join.range := by
  have hs := (Splice.mem_region (z := z) h).1
  rw [Splice.coordinates (z := z) h] at hs ⊢
  exact j.normalized_mem hs (cap_small _ _) (cap_large _ _)

end UniqueCFT.Selection.Loop.Join
end
