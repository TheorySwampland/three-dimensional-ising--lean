module

public import UniqueCFT.Lattice.Inner.Polygon.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite rectangle estimate controls a pair of translated unit
secants at comparable scales, with a uniform coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

open UniqueCFT.Entropy.Sweep.Inner.Polygon

namespace PolygonLabel

def rectangleEnvelope (ν : CriticalState) (C v t : ℝ) :=
  C + C * 1000 * shiftedArm ν (v/100) t + 8 * shiftedArm ν v t

def rectangleFactor (α C : ℝ) := C + (C*1000+8) * 100^α

variable {ν : CriticalState} {C v u α t : ℝ} {f g : ℝ → ℝ}

theorem rectangleFactor_nonneg (α : ℝ) (hC : 0 ≤ C) : 0 ≤ rectangleFactor α C := by
  unfold rectangleFactor
  positivity

theorem rectangleCost_le (ν : CriticalState) (hC : 0 ≤ C) (hv : 0 < v) (s : ℝ) :
    rectangleCost (planeEntropy ν) C (v*exp s) ≤ rectangleEnvelope ν C v s := by
  have he := mul_le_mul_of_nonneg_left
    (excess_le_shiftedArm ν (div_pos hv (by norm_num : (0:ℝ) < 100))
      (by norm_num : (1:ℝ) ≤ 1000) s) hC
  have hf := excess_le_shiftedArm ν hv (by norm_num : (1:ℝ) ≤ 8) s
  rw [show v/100*exp s = v*exp s/100 by ring] at he
  unfold rectangleCost rectangleEnvelope
  linarith only [he,hf]

theorem smooth_add (hf : Weighted α f t) (hg : Weighted α g t) :
    smooth α (fun s => f s + g s) t = smooth α f t + smooth α g t := by
  unfold smooth
  simp only [mul_add]
  exact integral_add hf hg

theorem smooth_scale (α C t : ℝ) (f : ℝ → ℝ) :
    smooth α (fun s => C * f s) t = C * smooth α f t := by
  unfold smooth
  simp_rw [mul_left_comm (timeKernel α _) C,integral_const_mul]

theorem smooth_constant (hα : 0 < α) (C t : ℝ) :
    smooth α (fun _ => C) t = C := by
  rw [smooth,integral_mul_const,kernel_mass hα,one_mul]

theorem rectangleEnvelope_weighted (ν : CriticalState) (hα : 0 < α) (C v t : ℝ) :
    Weighted α (rectangleEnvelope ν C v) t :=
  ((weighted_const hα C t).add ((shiftedArm_weighted ν hα (v/100) t).scale (C*1000))).add
    ((shiftedArm_weighted ν hα v t).scale 8)

theorem rectangleEnvelope_le (ν : CriticalState) (hα : 0 < α) (hC : 0 ≤ C)
    (hu : 1 ≤ u) (hv : v ∈ Icc u (2*u)) (t : ℝ) :
    smooth α (rectangleEnvelope ν C v) t ≤
      rectangleFactor α C * u^α * (1 + armReading ν α 1 t) := by
  have hx : v/100 ∈ Icc (u/100) (2*u) :=
    ⟨by linarith only [hv.1],by linarith only [hu,hv.2]⟩
  have hy : v ∈ Icc (u/100) (2*u) := ⟨by linarith only [hu,hv.1],hv.2⟩
  have h₁ := (shiftedArm_weighted ν hα (v/100) t).scale (C*1000)
  have h₂ := (shiftedArm_weighted ν hα v t).scale 8
  have h₃ := weighted_const hα C t
  have h₄ := mul_le_mul_of_nonneg_left (shiftedArm_smooth ν hα hu hx t)
    (by positivity : 0 ≤ C*1000)
  have h₅ := mul_le_mul_of_nonneg_left (shiftedArm_smooth ν hα hu hy t)
    (by norm_num : (0:ℝ) ≤ 8)
  have ha := one_le_rpow hu hα.le
  have hc := le_mul_of_one_le_right hC
    (one_le_mul_of_one_le_of_one_le ha (le_add_of_nonneg_right (unit_reading_nonneg ν hα t)))
  have hk : 0 ≤ (C*1000+8) * 100^α * u^α :=
    mul_nonneg (by positivity) (zero_le_one.trans ha)
  unfold rectangleEnvelope rectangleFactor
  rw [smooth_add (h₃.add h₁) h₂,smooth_add h₃ h₁,smooth_constant hα,
    smooth_scale,smooth_scale]
  linarith only [h₄,h₅,hc,hk]

end PolygonLabel

end UniqueCFT.Selection.FiniteArm
end
