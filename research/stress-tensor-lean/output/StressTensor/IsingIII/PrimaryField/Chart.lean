module

public import StressTensor.IsingIII.PrimaryField.Polarization
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Point.Main
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Box.Image
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The magnetic chart sends the sphere center to the unit time
point. Subtracting that point leaves a special conformal map, the
positive scale two and a proper quarter turn. The primary slot and
every magnetic slot contribute their own length factors. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PrimaryField

open Filter Set QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D hiding box Site
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
  (Index Kernel IsPrimaryKernel Reads NoHigherSpin)
open RadialSpin.Intrinsic
open scoped Topology

variable {n ℓ : ℕ} {Δ r : ℝ} {Y : Config 2 n} {c : Point 2} {K : Kernel ℓ}

open DoubleCone (ex k theta euclideanDenom euclideanScale k_apply k_inv radius_ex
  euclideanDenom_pos euclideanScale_pos)
open Matrix

def frame : Tensor := !![0,1,0; -1,0,0; 0,0,1]

theorem frame_orthogonal : frame.transpose * frame = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]

theorem frame_det : frame.det = 1 := by
  norm_num [frame, Matrix.det_fin_three]

theorem frame_apply (x : Point 2) : frame.mulVec x = ![x 1,-x 0,x 2] := by
  funext i
  fin_cases i <;> simp [frame,mulVec,dotProduct,Fin.sum_univ_three]

theorem box_away (hY : Y ∈ box n) (i : Fin n) : Y i ≠ ex := by
  intro he
  have hh := box_radius hY i
  rw [he,radius_ex] at hh
  exact lt_irrefl _ hh

theorem denom_ex (x : Point 2) : specialDenom ex x = euclideanDenom x := by
  have he : sqLength ex = 1 := by rw [← radius_sq,radius_ex,one_pow]
  rw [specialDenom, he, one_mul, euclideanDenom,radius_sq]
  simp [ex,dotProduct,Fin.sum_univ_three]

theorem frame_center {x : Point 2} (hx : x ≠ ex) :
    frame.mulVec ((2:ℝ) • specialMap ex x) = k x - axis 0 := by
  have hd := euclideanDenom_pos hx
  rw [frame_apply,k_apply,specialMap,denom_ex,← radius_sq]
  funext i
  fin_cases i <;> norm_num [axis,ex, Pi.single_apply] <;> field_simp
  · rw [show vecHead (vecTail x) = x 1 from rfl]
    unfold euclideanDenom
    ring
  · rfl
  · rfl

def centered (Y : Config 2 n) : Config 2 n := fun i => k (Y i) - axis 0

def chartWeight (Δ : ℝ) (Y : Config 2 n) : ℝ := ∏ i, euclideanScale (Y i) ^ Δ

theorem chart_weight (hY : Y ∈ box n) (Δ : ℝ) :
    chartWeight Δ Y = (∏ i, specialDenom ex (Y i) ^ (-Δ)) * ((2:ℝ)^Δ)^n := by
  have he (i : Fin n) :
      euclideanScale (Y i)^Δ = specialDenom ex (Y i)^(-Δ) * (2:ℝ)^Δ := by
    have hp := euclideanDenom_pos (box_away hY i)
    rw [euclideanScale,denom_ex,Real.div_rpow zero_le_two hp.le, Real.rpow_neg hp.le,
      div_eq_mul_inv,mul_comm]
  simp only [chartWeight,he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem special_regular (hY : Y ∈ box n) :
    Function.Injective (fun i => specialMap ex (Y i)) ∧ ∀ i, specialMap ex (Y i) ≠ 0 := by
  have hd (i : Fin n) : 0 < specialDenom ex (Y i) := by
    rw [denom_ex]; exact euclideanDenom_pos (box_away hY i)
  refine ⟨fun i j he => box_injective hY (specialMap_injective (hd i) (hd j) he),?_⟩
  intro i he
  have hz : 0 < specialDenom ex 0 := by simp [specialDenom,sqLength]
  have h₀ : specialMap ex 0 = 0 := by simp [specialMap,sqLength]
  exact far_ne (box_radius hY i) (specialMap_injective (hd i) hz (he.trans h₀.symm))

theorem kernel_chart (hK : IsPrimaryKernel Δ ℓ K) (hY : Y ∈ box n) (v : Index ℓ) :
    K n v Y = (((2:ℝ)^((ℓ:ℝ)+1) * chartWeight Δ Y : ℝ) : ℂ) *
      ∑ w : Index ℓ, ((∏ i, frame (w i) (v i) : ℝ) : ℂ) * K n w (centered Y) := by
  let X := fun i => specialMap ex (Y i)
  have hd (i : Fin n) : 0 < specialDenom ex (Y i) := by
    rw [denom_ex]; exact euclideanDenom_pos (box_away hY i)
  have he : K n v Y = ((∏ i, specialDenom ex (Y i) ^ (-Δ) : ℝ) : ℂ) * K n v X :=
    hK.conformal n Y (box_injective hY) (fun i => far_ne (box_radius hY i)) ex hd v
  obtain ⟨hi,hn⟩ := special_regular hY
  have hs := hK.dilation n X hi hn 2 two_pos v
  have hu : Function.Injective (fun i => (2:ℝ) • X i) := fun _ _ h =>
    hi (smul_right_injective (Point 2) (by norm_num : (2:ℝ) ≠ 0) h)
  have hl := hK.rotation n _ hu (fun i => smul_ne_zero two_pos.ne' (hn i))
    frame frame_orthogonal frame_det v
  have ha : (fun i => frame.mulVec ((2:ℝ) • X i)) = centered Y :=
    funext fun i => frame_center (box_away hY i)
  rw [ha] at hl
  rw [he,hs,hl,chart_weight hY, Real.rpow_add two_pos,
    mul_comm (n:ℝ) Δ,Real.rpow_mul_natCast zero_le_two]
  simp only [Complex.ofReal_mul]
  ring

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.frame
#check @StressTensor.IsingIII.PrimaryField.frame_orthogonal
#check @StressTensor.IsingIII.PrimaryField.frame_det
#check @StressTensor.IsingIII.PrimaryField.frame_apply
#check @StressTensor.IsingIII.PrimaryField.box_away
#check @StressTensor.IsingIII.PrimaryField.denom_ex
#check @StressTensor.IsingIII.PrimaryField.frame_center
#check @StressTensor.IsingIII.PrimaryField.centered
#check @StressTensor.IsingIII.PrimaryField.chartWeight
#check @StressTensor.IsingIII.PrimaryField.chart_weight
#check @StressTensor.IsingIII.PrimaryField.special_regular
#check @StressTensor.IsingIII.PrimaryField.kernel_chart

#print axioms StressTensor.IsingIII.PrimaryField.frame
#print axioms StressTensor.IsingIII.PrimaryField.frame_orthogonal
#print axioms StressTensor.IsingIII.PrimaryField.frame_det
#print axioms StressTensor.IsingIII.PrimaryField.frame_apply
#print axioms StressTensor.IsingIII.PrimaryField.box_away
#print axioms StressTensor.IsingIII.PrimaryField.denom_ex
#print axioms StressTensor.IsingIII.PrimaryField.frame_center
#print axioms StressTensor.IsingIII.PrimaryField.centered
#print axioms StressTensor.IsingIII.PrimaryField.chartWeight
#print axioms StressTensor.IsingIII.PrimaryField.chart_weight
#print axioms StressTensor.IsingIII.PrimaryField.special_regular
#print axioms StressTensor.IsingIII.PrimaryField.kernel_chart
