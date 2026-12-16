module

public import UniqueCFT.Lattice.Fusion.Leg.Read
public import UniqueCFT.Lattice.Fusion.Leg.Remote
import UniqueCFT.Lattice.Sharp.Support
import Mathlib.Tactic.Linarith

/-! The exterior single-source magnetic factor varies on its own
physical scale, uniformly in the amplitude of the test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D Mixing MeasureTheory IsingI.BoxHit
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

/-- The constants are independent of the test and the choice of its
normalization because the denominator dominates the absolute reading. -/
theorem sinhLeg_mirror (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (p : NormalizationTest) {f : RealTest},
      WindowTest (1/2) 1 f → ∀ m : ℕ, b ≤ m →
        ∀ z : Site, (∀ i, z i % 2 = 0) → 8*latticeRadius z ≤ m →
          |sinhLeg ν p m f z / Real.sqrt (density ν m) -
            sinhLeg ν p m f 0 / Real.sqrt (density ν m)| ≤
              C * ((latticeRadius z:ℝ) / m) := by
  obtain ⟨b,C,hC,h⟩ := response_at_origin ν
  refine ⟨b+1,C,hC,?_⟩
  intro p f hf m hm
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha := inv_pos.mpr hp
  obtain ⟨T,ht,hl⟩ := Coupling.exists_spin_local ν p ha hf.1
  have hfar (w : Site) (hw : w ∈ T) : m ≤ 2 * latticeRadius w := by
    have hw' : 1/2 < ‖latticePoint (m:ℝ)⁻¹ w‖ := (hf.2.2 (ht w hw)).1
    rw [scaled_norm ha,lt_inv_mul_iff₀ hp] at hw'
    exact_mod_cast (show (m:ℝ) ≤ 2 * latticeRadius w by linarith only [hw'])
  have hs : SpinLocal T (sinhReading ν p m f) :=
    fun σ τ he => congrArg Real.sinh (hl σ τ he)
  have hc : SpinLocal T (coshReading ν p m f) :=
    fun σ τ he => congrArg Real.cosh (hl σ τ he)
  have hpos : 0 < ∫ σ, coshReading ν p m f σ ∂ν.val.toMeasure := by
    have h₁ (σ : SpinConfiguration) : 1 ≤ coshReading ν p m f σ := Real.one_le_cosh _
    apply zero_lt_one.trans_le
    simpa using integral_mono (integrable_const (1:ℝ)) (hc.integrable ν.val) h₁
  have hle (σ : SpinConfiguration) : |sinhReading ν p m f σ| ≤ coshReading ν p m f σ := by
    let x := normalizedMagnetization ν p (m:ℝ)⁻¹ σ f
    change |Real.sinh x| ≤ Real.cosh x
    rw [abs_le]
    constructor
    · linarith only [Real.sinh_add_cosh x,Real.exp_pos x]
    · linarith only [Real.cosh_sub_sinh x,Real.exp_pos (-x)]
  exact h (show b ≤ m by omega) hs hfar hpos
    (integral_mono (hs.abs.integrable ν.val) (hc.integrable ν.val) hle)

end UniqueCFT.Fusion
end
