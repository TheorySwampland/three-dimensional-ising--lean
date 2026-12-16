module

public import UniqueCFT.Selection.Loop.Repair.Definition
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual two radii are the outer radius and the cap radius.
Their joint law is supported on a fixed rectangle with a uniform
density bound, including after the common time shift. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Lower

open MeasureTheory Set Filter Real UniqueCFT.Geometry AngularProbe
open scoped Classical ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω} {D : ℝ}

def shear (z : ℝ × ℝ) := (z.1+z.2,z.2)

theorem preserve : MeasurePreserving shear volume volume :=
  measurePreserving_add_prod (volume : Measure ℝ) volume

def labels (u : ℝ) := shear ∘ Splice.physical u

theorem measurable_labels (u : ℝ) : Measurable (labels u) :=
  preserve.measurable.comp (Splice.measurable_physical _)

theorem labels_eq (u : ℝ) (z : (ℝ × ℝ) × ℝ) :
    labels u z = (exp ((logRadii z).1-u),
      (exp ((logRadii z).1-u)-exp ((logRadii z).2-u))/2) := by
  simp only [labels,shear,Splice.physical,Splice.pair,Splice.centered,Function.comp_apply,
    Prod.map,Prod.mk.injEq,and_true]
  ring

omit [MeasurableSpace Ω] in
theorem coordinates {u : ℝ} {z : Sample Ω} (h : LoopRange (Splice.centered u z.1)) :
    labels u z.1 = (innerRadius u z + 2*capRadius u z,capRadius u z) := by
  rw [labels,Function.comp_apply,Splice.coordinates (z := z) h,shear]
  exact Prod.ext (by dsimp; ring) rfl

theorem supported (h : Q.Tight) (u : ℝ) :
    ∀ᵐ z ∂testedRadii P.a P.b Q.φ Q.χ u, labels u z ∈ window := by
  filter_upwards [h.physical u] with z hz
  rw [labels_eq]
  refine ⟨hz.1,?_⟩
  change (exp ((logRadii z).1-u)-exp ((logRadii z).2-u))/2 ∈ Icc (11/12:ℝ) (13/12)
  constructor <;> linarith only [hz.1.1,hz.1.2,hz.2.1,hz.2.2]

theorem density (h : Q.Tight) (hd : Splice.Density Q D) (u : ℝ) :
    Measure.map (labels u) (testedRadii P.a P.b Q.φ Q.χ u) ≤
      ENNReal.ofReal D • volume.restrict window := by
  have hh := Measure.map_mono (hd u) preserve.measurable
  rw [Measure.map_map preserve.measurable (Splice.measurable_physical _),
    Measure.map_smul _ preserve.measurable.aemeasurable,preserve.map_eq] at hh
  have hm : ∀ᵐ p ∂(testedRadii P.a P.b Q.φ Q.χ u).map (labels u), p ∈ window :=
    (ae_map_iff (measurable_labels u).aemeasurable measurable_window).mpr (supported h u)
  have he := Measure.restrict_mono (subset_refl window) hh
  rw [show shear ∘ Splice.physical u = labels u from rfl,
    Measure.restrict_eq_self_of_ae_mem hm,Measure.restrict_smul] at he
  exact he

theorem tested {δ : ℝ} (h : Q.Tight) (hd : Splice.Density Q D) (u : ℝ)
    (hδ : δ ∈ Icc 0 (1/10000)) {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ z, F (labels u z).1 (labels u z).2 ∂testedRadii P.a P.b Q.φ Q.χ u) ≤
      ENNReal.ofReal D * (32 *
        ∫⁻ T in Icc (4:ℝ) 8, ∫⁻ r in Icc (2:ℝ) 4 ∩ {r | T-r ∈ Icc 2 4},
          F (RepairRadius.outer δ (T-r) r) (RepairRadius.small r)) := by
  have hi := lintegral_mono' (density h hd u) (le_refl (Function.uncurry F))
  rw [lintegral_map hF (measurable_labels _),lintegral_smul_measure] at hi
  refine hi.trans (mul_le_mul_right ?_ _)
  change (∫⁻ z in Icc (23/8:ℝ) (25/8) ×ˢ Icc (11/12:ℝ) (13/12),
    Function.uncurry F z ∂(volume : Measure ℝ).prod volume) ≤ _
  rw [setLIntegral_prod _ hF.aemeasurable]
  exact RepairRadius.pullback hδ hF

end UniqueCFT.Selection.Loop.Lower
end
