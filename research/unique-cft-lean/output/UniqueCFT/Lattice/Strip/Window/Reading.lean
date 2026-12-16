module

public import UniqueCFT.Lattice.Strip.Window.Actual
public import UniqueCFT.Lattice.Strip.Window.Rate
public import UniqueCFT.Lattice.Planar.Canonical

/-! A single rectangle reading for every subsequential field law.
The value depends on the field law alone. On the magnetic limit set
its definition agrees with every choice of physical reference data. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Sweep Planar QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Coupling (globalGerm)
open scoped Classical

/-- A total extension of the physical reading. The zero branch is
irrelevant on every subsequential scaling limit. -/
def physicalReading (μ : FieldLaw) : ℝ → ℝ → ℝ → ℝ :=
  if h : Nonempty (Records μ) then
    reading (vacuum globalGerm μ.toMeasure) h.some.net
  else 0

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

include hμ

theorem physicalReading_eq (D : Records μ) :
    physicalReading μ = reading (vacuum globalGerm μ.toMeasure) D.net := by
  rw [physicalReading, dite_eq_left (show Nonempty (Records μ) from ⟨D⟩)]
  exact congrArg (reading (vacuum globalGerm μ.toMeasure))
    (Records.unique_of_limit _ (ν := ν) hμ D)

theorem physical_fixed {K N : ℕ → ℝ} (hm : Matched N K)
    (ha : ∀ᶠ n in atTop, a n = (K n)⁻¹) :
    FixedRectangles (planeEntropy ν) (physicalReading μ) N := by
  let D := Planar.canonical (ν := ν) hμ
  rw [physicalReading_eq (ν := ν) hμ D]
  have ht := physical_trials (ν := ν) D hμ hm.target ha
  exact ht.fixedRectangles ν hm (Rigid.values (D.rigid_of_limit (ν := ν) hμ) ht.unit)

private theorem inverse_mesh :
    Tendsto (fun n => (a n)⁻¹) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hμ.1.2, Eventually.of_forall hμ.1.1⟩)

theorem physical_rectangles :
    FixedRectangles (planeEntropy ν) (physicalReading μ) (fun n => (a n)⁻¹) :=
  physical_fixed (ν := ν) hμ (Matched.refl (inverse_mesh (ν := ν) hμ))
    (.of_forall fun _ => (inv_inv _).symm)

theorem physical_rate {w : ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 w)) (hw : 0 < w) :
    Tendsto (fun n => (a n)⁻¹ * stripGap (planeEntropy ν) ((a n)⁻¹ * r n)) atTop
      (𝓝 (canonicalRate (physicalReading μ) w)) :=
  planeStrip_canonical ν (inverse_mesh (ν := ν) hμ) hr hw (physical_rectangles (ν := ν) hμ)

theorem physical_square {w : ℝ} (hw : 0 < w) :
    Tendsto (fun L : ℝ => physicalReading μ L L w / L) atTop
      (𝓝 (canonicalRate (physicalReading μ) w)) :=
  planeStrip_square ν (inverse_mesh (ν := ν) hμ) hw (physical_rectangles (ν := ν) hμ)


end UniqueCFT.StripWindow
end
