module

public import StressTensor.IsingIII.TTT.Wick.Transport.Agreement

/-! In the finite chart with the third insertion at the origin, a shift of
both inverted positions preserves agreement. This yields every pair of
distinct nonzero positions from a collinear triple. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open StressTensor.TwoPoint

open StressTensor.Primary.Cocycle

variable {F : Two} {G : Three} {p q : ℝ} {v w b : Point 2}

theorem Agrees.shift (he : Agrees G p q (Kelvin.inv v) (Kelvin.inv w) 0)
    (h : Covariant F G) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) (hvb : v ≠ b) (hwb : w ≠ b) :
    Agrees G p q (Kelvin.inv (v - b)) (Kelvin.inv (w - b)) 0 := by
  by_cases hb : b = 0
  · simpa only [hb, sub_zero] using he
  have hs : Agrees G p q (chart b v) (chart b w) b := by
    have hs := he.motion h (Kelvin.inv_bijective.1.ne hvw) (inv_ne hv) (inv_ne hw)
      b (sqLength_pos hb) b
    rw [mulVec_zero, smul_zero, zero_add] at hs
    exact hs
  have h₁ : chart b v ≠ b := by simpa only [chart_zero] using (chart_injective hb).ne hv
  have h₂ : chart b w ≠ b := by simpa only [chart_zero] using (chart_injective hb).ne hw
  have h₃ := (chart_injective hb).ne hvw
  have hi := hs.invert h h₃ h₁ h₂ (chart_ne hb hvb) (chart_ne hb hwb) hb
  have ht := hi.translate h (Kelvin.inv_bijective.1.ne h₃) (Kelvin.inv_bijective.1.ne h₁)
    (Kelvin.inv_bijective.1.ne h₂) (-Kelvin.inv b)
  rwa [← sub_eq_add_neg, ← sub_eq_add_neg, add_neg_cancel, shift_position hb hv hvb,
    shift_position hb hw hwb] at ht

private theorem inv_twice (v : Point 2) :
    Kelvin.inv (v + v) + Kelvin.inv (v + v) = Kelvin.inv v := by
  rw [← two_smul ℝ (Kelvin.inv (v + v)), ← two_smul ℝ v, Kelvin.inv, Kelvin.inv,
    radius_sq, radius_sq, sqLength_smul, smul_smul, smul_smul, mul_inv]
  congr 1
  ring

/-- An axial triple at inverted positions with difference `d`. -/
theorem Agrees.line (h : Covariant F G) (ha : TripleAxis G p q) {d : Point 2} (hd : d ≠ 0) :
    Agrees G p q (Kelvin.inv d) (Kelvin.inv (d + d)) 0 := by
  have hn : -Kelvin.inv (d + d) ≠ 0 :=
    neg_ne_zero.mpr (inv_ne (by rw [← two_smul ℝ d]; exact smul_ne_zero two_ne_zero hd))
  obtain ⟨n, hs⟩ := mirror_direction hn
  have he := (Agrees.axis ha).motion h (neg_ne_zero.mpr pole_ne) pole_opposite pole_ne.symm
    n (radius_pos_of_ne _ hn) (Kelvin.inv (d + d))
  rwa [mulVec_neg, smul_neg, hs, neg_neg, inv_twice, mulVec_zero, smul_zero, zero_add,
    neg_add_cancel] at he

theorem Agrees.chart_pair (h : Covariant F G) (ha : TripleAxis G p q)
    (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) :
    Agrees G p q (Kelvin.inv v) (Kelvin.inv w) 0 := by
  let d := w - v
  let b := d - v
  have hd : d ≠ 0 := sub_ne_zero.mpr hvw.symm
  have h₂ : d + d ≠ 0 := by rw [← two_smul ℝ d]; exact smul_ne_zero two_ne_zero hd
  have h₃ : d ≠ d + d := by
    intro he
    exact hd (add_left_cancel ((add_zero d).trans he)).symm
  have h₁ : d - b = v := sub_sub_cancel _ _
  have h₄ : d + d - b = w := by unfold b d; abel
  have hb₁ : d ≠ b := sub_ne_zero.mp (by rw [h₁]; exact hv)
  have hb₂ : d + d ≠ b := sub_ne_zero.mp (by rw [h₄]; exact hw)
  have he := (Agrees.line h ha hd).shift h hd h₂ h₃ hb₁ hb₂
  rwa [h₁, h₄] at he

end StressTensor.IsingIII.TTT.Wick
end
