module

public import StressTensor.IsingIII.Covariance.Template.Virial.Basic
public import StressTensor.IsingIII.Covariance.Template.Average.Decay
public import UniqueCFT.Lattice.Signed.Normalize
import UniqueCFT.Lattice.Signed.Parity

/-! Covariance is bilinear on local readings. A translation difference
on the first endpoint becomes a difference in the opposite direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Virial

open QFTModel.Ising3D
open UniqueCFT.Mixing
open MeasureTheory

variable {F G H : SpinConfiguration → ℝ} (ν : CriticalState)
    {S T U : Finset Site}

theorem cov_const (c : ℝ) (G : SpinConfiguration → ℝ) :
    spinCov ν (fun _ => c) G = 0 := by
  simp only [spinCov, integral_const_mul, integral_const, probReal_univ, one_smul, sub_self]

theorem cov_add (hf : SpinLocal S F) (hg : SpinLocal T G) (hh : SpinLocal U H) :
    spinCov ν (fun σ => F σ + G σ) H = spinCov ν F H + spinCov ν G H := by
  simp only [spinCov, add_mul]
  rw [integral_add ((hf.product hh).integrable ν.val) ((hg.product hh).integrable ν.val),
    integral_add (hf.integrable ν.val) (hg.integrable ν.val), add_mul, add_sub_add_comm]

theorem cov_scale (c : ℝ) (F G : SpinConfiguration → ℝ) :
    spinCov ν (fun σ => c * F σ) G = c * spinCov ν F G := by
  simp only [spinCov, mul_assoc, integral_const_mul, mul_sub]

theorem shift_shift (d x : Site) (F : SpinConfiguration → ℝ) :
    shiftReading x (shiftReading d F) = shiftReading (d + x) F := by
  funext σ
  simp only [shiftReading, add_assoc]

theorem cov_diff_left (hf : SpinLocal S F) (hg : SpinLocal T G) (d x : Site) :
    spinCov ν (fun σ => shiftReading d F σ - F σ) (shiftReading x G) =
      spinCov ν F (shiftReading (x + -d) G) - spinCov ν F (shiftReading x G) := by
  have he := spinCov_shift ν d hf (hg.shift (x + -d))
  rw [shift_shift, neg_add_cancel_right] at he
  rw [spinCov_sub_left ν ((hf.shift d).mono Finset.subset_union_left)
    (hf.mono Finset.subset_union_right) (hg.shift x), he]

theorem cov_diff_right (hf : SpinLocal S F) (hg : SpinLocal T G) (d x : Site) :
    spinCov ν F (shiftReading x (fun σ => shiftReading d G σ - G σ)) =
      spinCov ν F (shiftReading (x + d) G) - spinCov ν F (shiftReading x G) := by
  change spinCov ν F (fun σ => shiftReading x (shiftReading d G) σ - shiftReading x G σ) = _
  rw [shift_shift, add_comm d x, spinCov_sub_right ν hf
    ((hg.shift (x + d)).mono Finset.subset_union_left) ((hg.shift x).mono Finset.subset_union_right)]

end StressTensor.IsingIII.Covariance.Template.Virial
end
