module

public import QFTModel.Ising3D.Definition
public import UniqueCFT.Lattice.Report.Response.Invariant
public import UniqueCFT.Lattice.Report.Response.Projection
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut

/-! For each possible position of a single inside spin, centre the
predicting shell at that position. All predictions fit in the same outer
box and have identical magnetic charge and first absolute moment. -/

@[expose] public section
noncomputable section
namespace StressTensor.Spin

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing UniqueCFT.Report.Response
open UniqueCFT.Transfer (shell mem_shell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open IsingI.Harnack (radius_triangle)

variable {ν : CriticalState} {r R : ℕ} {x : Site} {S : Finset Site}
    {H : SpinConfiguration → ℝ}

theorem size_shift (ν : CriticalState) (hH : SpinLocal S H) (x : Site) :
    size ν (shiftReading x H) = size ν H :=
  hH.abs.integral_translate ν x

theorem prediction_in_box (ν : CriticalState) (hx : latticeRadius x ≤ r) :
    SpinLocal (box (2*r)) (shiftReading x (prediction ν r 0)) := by
  apply ((prediction_local ν r 0).shift x).mono
  intro i hi
  rw [mem_translate, mem_shell, sub_zero] at hi
  have h := radius_triangle i x 0
  rw [sub_zero, sub_zero] at h
  apply mem_box_iff_latticeRadius_le.mpr
  omega

theorem shifted_exterior (hx : latticeRadius x ≤ r) (hr : 2*r ≤ R)
    (hS : ∀ i ∈ S, R ≤ latticeRadius i) :
    ∀ i ∈ translate (-x) S, r ≤ latticeRadius i := by
  intro i hi
  rw [mem_translate, sub_neg_eq_add] at hi
  have h := radius_triangle (i+x) x 0
  rw [sub_zero, add_sub_cancel_right, sub_zero] at h
  have := hS _ hi
  omega

/-- Pairing with any exterior observable is unchanged when the inside
spin is predicted on its own shell. -/
theorem prediction_pairing (ν : CriticalState) (hr : 0 < r) (hx : latticeRadius x ≤ r)
    (hR : 2*r ≤ R) (hS : ∀ i ∈ S, R ≤ latticeRadius i) (hH : SpinLocal S H) :
    spinCov ν (shiftReading x (prediction ν r 0)) H =
      ∫ σ, spinValue σ x * H σ ∂ν.val.toMeasure := by
  have hc : shiftReading x (shiftReading (-x) H) = H := by
    funext σ
    simp [shiftReading, add_assoc]
  have ht := covariance_shift ν (prediction_local ν r 0) (hH.shift (-x)) x
  rw [hc, prediction_inner ν hr (shifted_exterior hx hR hS) (hH.shift (-x))] at ht
  refine ht.trans ?_
  simpa only [shiftReading, spinValue, ConstructiveQFT.Model.Ising3D.ScalingLimit.spinValue,
    add_neg_cancel] using
    ((spin_local x).product hH).integral_translate ν (-x)

variable {L : Functional} {K C ζ : ℝ} {b : ℕ}

/-- The leading term is independent of the position inside the central
box. The exterior test may have arbitrary finite support outside radius R. -/
theorem common_term (hL : Magnetic ν L K) (hd : SignedDeterminant ν)
    (h : Principal ν L b C ζ) (hb : 0 < b) (hr : 0 < r) (hR : b*(2*r) ≤ R)
    (hx : latticeRadius x ≤ r) (hS : ∀ i ∈ S, R ≤ latticeRadius i) (hH : SpinLocal S H) :
    |(∫ σ, spinValue σ x * H σ ∂ν.val.toMeasure) - L (prediction ν r 0) * central ν H| ≤
      C * (((2*r : ℕ) : ℝ) / R)^ζ * (arm ν R / arm ν (2*r)) *
        size ν (prediction ν r 0) * size ν H := by
  have hR' := (Nat.le_mul_of_pos_left _ hb).trans hR
  have hp := prediction_local ν r 0
  have he := h (2*r) R (by omega) hR S hS _ H (prediction_in_box ν hx) hH
  rw [prediction_pairing ν hr hx hR' hS hH, hL.shift hd hp x, size_shift ν hp x] at he
  exact he

end StressTensor.Spin
end
