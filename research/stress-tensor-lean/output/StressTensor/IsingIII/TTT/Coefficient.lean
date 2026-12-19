module

public import StressTensor.IsingIII.TTT.Rotation

/-! The reflection kills the odd contractions. A quarter turn identifies
the two vector components. One further rotation with cosine 3/5 and sine
4/5 identifies the two spin-two norms and the remaining mixed coefficient. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {K : Kernel}

theorem odd_zero (h : IsAdmissible K) :
    axial K longitudinal tiltX tiltY = 0 ∧
    axial K longitudinal transverse shear = 0 ∧
    axial K transverse tiltX tiltY = 0 ∧
    axial K shear tiltX tiltX = 0 ∧
    axial K shear tiltY tiltY = 0 := by
  obtain ⟨hn, hw, hs, hx, hy⟩ := mirror_basis
  have e₁ := axial_mirror h longitudinal tiltX tiltY
  have e₂ := axial_mirror h longitudinal transverse shear
  have e₃ := axial_mirror h transverse tiltX tiltY
  have e₄ := axial_mirror h shear tiltX tiltX
  have e₅ := axial_mirror h shear tiltY tiltY
  simp only [hn, hw, hs, hx, hy, axial_neg₁, axial_neg₂ h, axial_neg₃ h] at e₁ e₂ e₃ e₄ e₅
  exact ⟨by linarith only [e₁], by linarith only [e₂], by linarith only [e₃],
    by linarith only [e₄], by linarith only [e₅]⟩

theorem quarter_turn (h : IsAdmissible K) :
    axial K longitudinal tiltY tiltY = beta K ∧
    axial K transverse tiltY tiltY = -delta K := by
  have hc : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  have e₁ := axial_turn h hc longitudinal tiltX tiltX
  have e₂ := axial_turn h hc transverse tiltX tiltX
  rw [turn_longitudinal hc, turn_tiltX] at e₁
  rw [turn_transverse, turn_tiltX] at e₂
  norm_num [axial_neg₁] at e₁ e₂
  exact ⟨e₁, by unfold delta; linarith only [e₂]⟩

theorem transverse_norm (h : IsAdmissible K) :
    axial K longitudinal transverse transverse = 2 * gamma K ∧
    axial K longitudinal shear shear = 2 * gamma K := by
  have hw : axial K longitudinal transverse transverse = 2 * gamma K := by
    rw [gamma, mul_div_cancel₀ _ two_ne_zero, axial_swap₁₂ h]
  have hc : (3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2 = 1 := by norm_num
  have he := axial_turn h hc longitudinal transverse transverse
  have hz := (odd_zero h).2.1
  rw [turn_longitudinal hc, turn_transverse] at he
  simp only [axial_add₂ h, axial_add₃ h, axial_smul₂ h, axial_smul₃ h,
    axial_swap₂₃ h longitudinal transverse shear, hz] at he
  exact ⟨hw, by linarith only [hw, he]⟩

theorem shear_mixed (h : IsAdmissible K) : axial K shear tiltX tiltY = delta K := by
  have hc : (3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2 = 1 := by norm_num
  have he := axial_turn h hc transverse tiltX tiltX
  obtain ⟨_, _, hxy, hxx, hyy⟩ := odd_zero h
  have hd : axial K transverse tiltX tiltX = delta K := rfl
  rw [turn_transverse, turn_tiltX] at he
  simp only [axial_add₁, axial_add₂ h, axial_add₃ h, axial_smul₁, axial_smul₂ h, axial_smul₃ h,
    axial_swap₂₃ h transverse tiltX tiltY, axial_swap₂₃ h shear tiltX tiltY,
    hxy, hxx, hyy, hd, (quarter_turn h).2] at he
  linarith only [he]

end StressTensor.IsingIII.TTT
end
