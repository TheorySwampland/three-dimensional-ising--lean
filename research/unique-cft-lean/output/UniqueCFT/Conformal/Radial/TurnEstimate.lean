module

public import UniqueCFT.Conformal.Radial.TurnKernel
public import UniqueCFT.Conformal.Radial.TurnCost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply Cauchy–Schwarz to insertions after subtracting their values
at the origin. The transverse pair detects the rotation difference
itself. The diagonal pair controls the two norms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Real QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {u v : Space μ} {i j : Fin 3}

private theorem left_pair (hu : Primary hμ hcf.1 d u) (hv : Primary hμ hcf.1 d v)
    {x : Point 2} (hx : radius x < 1) :
    ⟪fieldAt hμ hcf.1 d u x,v⟫ = ⟪u,v⟫ := by
  rw [real_inner_comm,Primary.pair hμ hcf hv hu.mode hx,real_inner_comm]

theorem primary_displacement (hu : Primary hμ hcf.1 d u) (i : Fin 3)
    (hd : d ≤ 3) (hr : 0 < r) (hr' : r < 1/4) (hs : r^2 ≤ 1/100) :
    ‖fieldAt hμ hcf.1 d u (r • axis i) - u‖^2 ≤ 13/2*r^2*‖u‖^2 := by
  have hx := (radius_axis_smul i hr).trans_lt (show r < 1 by linarith only [hr'])
  rw [norm_sub_sq_real,primary_diagonal hμ hcf hu i hr hr',left_pair hμ hcf hu hu hx,
    real_inner_self_eq_norm_sq]
  have he := TurnCost.diagonal hd (sq_pos_of_pos hr) hs
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ‖u‖)]

theorem transverse_displacement (hu : Primary hμ hcf.1 d u) (hv : Primary hμ hcf.1 d v)
    (hij : i ≠ j) (hd : d ≤ 3) (hr : 0 < r) (hr' : r < 1/4)
    (hs : r^2 ≤ 1/100) {a : ℝ} (ht : tan a = r^2) :
    (1+(r^2)^2)^(-d) * ⟪u,turn hμ i j a v⟫ - ⟪u,v⟫ ≤ 13/2*r^2*(‖u‖*‖v‖) := by
  have hx := (radius_axis_smul i hr).trans_lt (show r < 1 by linarith only [hr'])
  have hy := (radius_axis_smul j hr).trans_lt (show r < 1 by linarith only [hr'])
  have h := TurnCost.cauchy (sq_pos_of_pos hr) u v _ _
    (primary_displacement hμ hcf hu i hd hr hr' hs) (primary_displacement hμ hcf hv j hd hr hr' hs)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,
    primary_transverse hμ hcf hu hv hij hr hr' ht,left_pair hμ hcf hu hv hx,
    Primary.pair hμ hcf hu hv.mode hy,sub_self,sub_zero] at h
  exact h

theorem turn_cost (hv : Primary hμ hcf.1 d v) (hij : i ≠ j) (hd : d ≤ 3)
    {a : ℝ} (ht : 0 < tan a) (hs : tan a ≤ 1/100) :
    ‖turn hμ i j a v - v‖ ≤ 7*tan a*‖v‖ := by
  let r := √(tan a)
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have he : r^2 = tan a := Real.sq_sqrt ht.le
  have hr' : r < 1/4 := by nlinarith only [he,hs]
  have hu := (hv.turn_primary hμ i j a).sub hμ hv
  have h := transverse_displacement hμ hcf hu hv hij hd hr hr' (he.trans_le hs) he.symm
  rw [he] at h
  exact TurnCost.displacement _ _ ht (TurnCost.transverse hd ht hs) h

end UniqueCFT.Radial
end
