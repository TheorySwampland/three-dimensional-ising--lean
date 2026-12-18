module

public import StressTensor.Shear.Fusion.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Diagonal magnetic pairs generate an exact double-reflection state.
Its projection at dimension three determines all other frame coefficients. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Fusion

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint StressTensor.Primary.Frame
open StressTensor.Primary (shear)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hs : IsScaleCovariant μ Δ} (hcf : IsConformalField μ Δ)
    {D : ShellData μ} {W : Tensor → Space μ} {e f : Point 2}

/-- The magnetic dyad difference in the unit-sphere Hilbert space. -/
def pairState (hs : IsScaleCovariant μ Δ) (D : ShellData μ) (e f : Point 2) : Space μ :=
  record hs D e - record hs D f

theorem pairState_eq (hs : IsScaleCovariant μ Δ) (D : ShellData μ) (e f : Point 2) :
    pairState hs D e f = shell hs 2 (difference D 0 e f 1) := by
  rw [pairState,record,record,difference,map_sub]

private theorem frame_zero :
    (mirror (axis 0)).motion plus = -minus ∧ (mirror (axis 0)).motion minus = -plus := by
  constructor <;> funext i <;> rw [mirror_axis] <;>
    fin_cases i <;> norm_num [plus,minus,axis,Pi.single_apply]

private theorem frame_one :
    (mirror (axis 1)).motion plus = minus ∧ (mirror (axis 1)).motion minus = plus := by
  constructor <;> funext i <;> rw [mirror_axis] <;>
    fin_cases i <;> norm_num [plus,minus,axis,Pi.single_apply]

private theorem frame_two :
    (mirror (axis 2)).motion plus = plus ∧ (mirror (axis 2)).motion minus = minus := by
  constructor <;> funext i <;> rw [mirror_axis] <;>
    fin_cases i <;> norm_num [plus,minus,axis,Pi.single_apply]

private theorem frame_swap :
    (mirror (axis 1-axis 0)).motion plus = plus ∧
      (mirror (axis 1-axis 0)).motion minus = -minus := by
  constructor <;> funext i <;> rw [mirror_apply] <;>
    fin_cases i <;> norm_num [plus,minus,axis,Pi.single_apply,UniqueCFT.sqLength,dotProduct,
      Fin.sum_univ_succ]; ring

theorem PairFrame.sector (h : PairFrame hμ hs D) : Sector hμ (pairState hs D plus minus) := by
  unfold pairState
  constructor
  · rw [UniqueCFT.Radial.Even,map_sub,h.even plus plus_radius,h.even minus minus_radius]
  · rw [map_sub,← h.mirror _ _ plus_radius,← h.mirror _ _ minus_radius,
      frame_zero.1,frame_zero.2,h.opposite _ minus_radius,h.opposite _ plus_radius,neg_sub]
  · rw [map_sub,← h.mirror _ _ plus_radius,← h.mirror _ _ minus_radius,
      frame_one.1,frame_one.2,neg_sub]
  · rw [map_sub,← h.mirror _ _ plus_radius,← h.mirror _ _ minus_radius,frame_two.1,frame_two.2]
  · rw [map_sub,← h.mirror _ _ plus_radius,← h.mirror _ _ minus_radius,
      frame_swap.1,frame_swap.2,h.opposite _ minus_radius]

theorem PairFrame.reflect_state (h : PairFrame hμ hs D) (y : Point 2)
    (he : radius e = 1) (hf : radius f = 1) :
    pairState hs D ((UniqueCFT.Radial.mirror y).motion e) ((UniqueCFT.Radial.mirror y).motion f) =
      reflect hμ y (pairState hs D e f) := by
  rw [pairState,pairState,h.mirror _ _ he,h.mirror _ _ hf,map_sub]

theorem Visible.nonzero (h : Visible hs D) :
    component hs 3 (pairState hs D plus minus) ≠ 0 := by
  intro hz
  apply h
  rw [coordinate_apply,← pairState_eq,hz,smul_zero]

theorem base_coefficient (h : PairFrame hμ hcf.1 D) (hu : StressFrame hμ hcf.1 D W)
    (hsim : Simple hμ hcf.1) (hvis : Visible hcf.1 D) :
    ∃ c : ℝ, c ≠ 0 ∧
      component hcf.1 3 (pairState hcf.1 D plus minus) = c • W (shear plus minus) := by
  let x := W (shear plus minus)
  let y := component hcf.1 3 (pairState hcf.1 D plus minus)
  have hx : Direction hμ hcf.1 x := hu.direction
  have hy : Sector hμ y := h.sector.at_level hcf 3
  have hm : Mode hcf.1 3 y := component_mode hμ hcf 3 _
  let c := ⟪x,y⟫ / ‖x‖^2
  have hc : y = c • x := by
    apply sub_eq_zero.mp
    refine hsim x _ hx.sector hx.mode (hy.sub (hx.sector.smul _))
      (mode_sub hm (mode_smul hx.mode _)) ?_ hx.nonzero
    rw [inner_sub_right,real_inner_smul_right x x c,real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx.nonzero))).symm
  refine ⟨c,?_,hc⟩
  intro hzero
  exact hvis.nonzero (hc.trans (by rw [hzero,zero_smul]))

theorem frame_coefficient (h : PairFrame hμ hcf.1 D) (hu : StressFrame hμ hcf.1 D W)
    (hsim : Simple hμ hcf.1) (hvis : Visible hcf.1 D) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ e f : Point 2, radius e = 1 → radius f = 1 → e ⬝ᵥ f = 0 →
      component hcf.1 3 (pairState hcf.1 D e f) = c • W (shear e f) := by
  obtain ⟨c,hc,hbase⟩ := base_coefficient hcf h hu hsim hvis
  refine ⟨c,hc,fun _ _ he hf hd => transfer (fun y => reflect hμ y)
    (fun e f => component hcf.1 3 (pairState hcf.1 D e f)) W
    (fun _ _ => map_smul _ _ _) ?_ hu.mirror hbase he hf hd⟩
  intro y e f h₁ h₂ _
  rw [h.reflect_state y h₁ h₂,component_reflect hμ hcf]

end StressTensor.Shear.Fusion
end
