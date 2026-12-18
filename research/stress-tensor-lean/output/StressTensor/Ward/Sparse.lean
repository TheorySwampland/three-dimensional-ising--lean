module

public import StressTensor.Ward.Scale
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import NonzeroQFT.FreeSpin
import NonzeroQFT.InsertionFiniteWick
import NonzeroQFT.WickGrowth

/-! The same scale applies to sparse weight errors, with the square
sum of the weights replacing the volume times their maximum square.
This allows entire boundary blocks to be dropped. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory UniqueCFT.Report.Response
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open QFTModel.Ising3D (SpinConfiguration)
open StressTensor.Contact (reading Level)

variable {D : Finset Site} {n k : ℕ} {B : ℝ}

private theorem pair_symmetry (ν : CriticalState) (x y : Site) :
    spinCorrelation ν (x-y) = spinCorrelation ν (y-x) := by
  rw [← ν.correlate y x, ← ν.correlate x y]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

private theorem weighted_row (ν : CriticalState) (D : Finset Site) (w : Site → ℝ) :
    (∫ σ, (reading D w σ)^2 ∂ν.val.toMeasure) ≤
      ∑ i ∈ D, (w i)^2 * ∑ j ∈ D, spinCorrelation ν (j-i) := by
  let H (i j : Site) := (w i)^2 * spinCorrelation ν (j-i)
  have h (i j : Site) : w i * w j * spinCorrelation ν (j-i) ≤ (H i j + H j i) / 2 := by
    dsimp only [H]
    rw [pair_symmetry ν i j]
    have h' := mul_nonneg (sq_nonneg (w i - w j)) (ν.spinCorrelation_nonneg (j-i))
    linarith
  refine (UniqueCFT.Sharp.spin_sum_square ν D w).trans_le
    ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_)
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => H j i), ← two_mul, mul_div_cancel_left₀ _ (by norm_num)]
  simp only [H, Finset.mul_sum]

def Budget (n : ℕ) (D : Finset Site) (w : Site → ℝ) (B : ℝ) : Prop :=
  (∑ x ∈ D, (w x)^2) ≤ B^2 * (n:ℝ)^3

theorem sparse_variance (ν : CriticalState) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ D ⊆ box n, ∀ B : ℝ, ∀ w : Site → ℝ,
      Budget n D w B → (∫ σ, (reading D w σ)^2 ∂ν.val.toMeasure) ≤
        (C * (B * (n:ℝ)^3 * arm ν n))^2 := by
  obtain ⟨A,hA,ha⟩ := ν.hasEnergyBound.exists_susceptibility_le_axial ν.selectionMMS
  refine ⟨Real.sqrt (8*A),by positivity,fun n hn D hd B w hw => ?_⟩
  have hv := ν.hasEnergyBound.axial_pos ν.selectionMMS n
  have hu : boxSusceptibility ν (2*n) ≤ A * (2*(n : ℝ))^3 * axialCorrelation ν n := by
    have hh := ha (2*n) (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (ν.axial_antitone (by omega)) (by positivity))
  refine (weighted_row ν D w).trans ((Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left ((Block.row_susceptibility ν hd hi).trans hu) (sq_nonneg (w i)))).trans ?_)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq ?_
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), mul_pow _ (arm ν n), arm_sq ν n]
  ring

end StressTensor.Ward
end
