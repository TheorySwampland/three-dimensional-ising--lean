module

public import UniqueCFT.Model.Balance
public import UniqueCFT.Lattice.Strip.Window.Reading

/-!
# The strip observable on the physical tangent space

A single function of the law works simultaneously for all critical
states, variance probes and convergent lattice sequences. On a fixed
tangent every translated time window reads the same strip value.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Real Entropy.Sweep Selection Selection.Loop
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {t : ℕ → ℝ} {α x y Δ : ℝ} {i : FieldLaw → ℝ → ℝ}

def physicalStrip (μ : FieldLaw) := canonicalRate (StripWindow.physicalReading μ)

theorem physical_rectangles (ν : CriticalState) (p : NormalizationTest) :
    ReadsRectangles ν p StripWindow.physicalReading := by
  intro a μ ht
  exact StripWindow.physical_rectangles (ν := ν) ht

theorem physical_strip (ν : CriticalState) (p : NormalizationTest) :
    HasStripReading ν p physicalStrip :=
  (physical_rectangles ν p).canonical

theorem HasStripReading.shift_fixed (h : HasStripReading ν p i)
    (ht : Tendsto t atTop atTop)
    (hm : Tendsto (magneticOrbit ν p ∘ t) atTop (𝓝 (lawProfile μ)))
    (hs : IsScaleCovariant μ Δ) (v : ℝ) :
    Tendsto (fun n => pairLog (planeEntropy ν) (t n + v)) atTop (𝓝 (i μ 1 / 2)) := by
  have hi := h.shift ht hm v
  have he : exp v * i μ (2 * exp v) = i μ 1 / 2 := by
    rw [h.fixed ((isSubsequentialScalingLimit_iff_magneticOrbit ht).mpr hm)
      hs (mul_pos two_pos (exp_pos v))]
    field_simp
  exact he ▸ hi

theorem BalancedTangent.strip_fixed (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (hs : IsScaleCovariant μ Δ) :
    x = physicalStrip μ 1 / 2 :=
  (h.identify_strip (physical_strip ν p) hα).trans
    ((physical_strip ν p).average_fixed hα h.field hs)

theorem BalancedTangent.shift_fixed (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (hs : IsScaleCovariant μ Δ) (v : ℝ) :
    Tendsto (fun n => pairLog (planeEntropy ν) (t n + v)) atTop (𝓝 x) := by
  rw [h.strip_fixed hα hs]
  exact (physical_strip ν p).shift_fixed h.late h.profile hs v

end UniqueCFT
end
