module

public import UniqueCFT.Entropy.Pulse.ThinSeries
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The quantitative statement for a fixed radius with the entire
family of admissible shallow marks. The upper bound does not depend on
the depth of the mark. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Pulse PulseWord.Algebra Set MeasureTheory
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {g : ℝ → ℝ}

def BoundAt (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (g : ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ {L m e : ℝ}, 0 < m → 2*m < L → 0 < e → e < R → 2*R*e < m^2 →
    chargeAt Ω (M (above 0)).commutant (M (capWindow (2*R) L)).commutant
      (M (shallowWindow L m e)) ≤ ENNReal.ofReal (seriesCost R L g)

theorem isolatedCost_of_ae
    (h : ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), BoundAt Ω M g R) : IsolatedCost Ω M := by
  intro L m e r s hm hl he hr hs hx
  have hp : Ioo r s ⊆ Ioi (0:ℝ) := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (he.trans hr).le)
  have ht := ae_restrict_of_ae_restrict_of_subset hp h
  have hv := isOpen_Ioo.measure_pos (μ := volume) (nonempty_Ioo.mpr hs)
  have : NeZero (volume.restrict (Ioo r s)) := ⟨mt Measure.restrict_eq_zero.mp hv.ne'⟩
  obtain ⟨R,hR,hb⟩ := ((ae_restrict_mem measurableSet_Ioo).and ht).exists
  exact ⟨R,hR,ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hb hm hl he (hr.trans hR.1) (by nlinarith only [hx,hR.2,he]))⟩

end UniqueCFT.Entropy.Isolated
end
