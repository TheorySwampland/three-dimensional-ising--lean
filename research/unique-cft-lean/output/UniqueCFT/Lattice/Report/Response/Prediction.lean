module

public import UniqueCFT.Lattice.Report.Response.Channel
public import UniqueCFT.Lattice.Report.Collar.PinnedCut
public import UniqueCFT.Lattice.Signed.Statement
import NonzeroQFT.FreeSpin
import NonzeroQFT.SelectionGibbs

/-! Prediction of a remote spin from a fixed cubic shell. Pairings with
arbitrary readings on the opposite side of the shell are preserved. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Transfer (shell mem_shell separates_shell)
open scoped Topology

variable (ν : CriticalState) {r R : ℕ} {y : Site}
    {S T : Finset Site} {F H : SpinConfiguration → ℝ}

def prediction (R : ℕ) (y : Site) :=
  recordPrediction ν.val {y} (shell 0 R) (fun σ => spinValue σ y)

theorem prediction_local (R : ℕ) (y : Site) :
    SpinLocal (shell 0 R) (prediction ν R y) := recordPrediction_local _ _ _ _

theorem prediction_pair (y : Site) (hf : SpinLocal (shell 0 R) F) :
    (∫ σ, prediction ν R y σ * F σ ∂ν.val.toMeasure) =
      ∫ σ, spinValue σ y * F σ ∂ν.val.toMeasure :=
  recordPrediction_pair _ (spin_local y) hf

theorem prediction_mean (R : ℕ) (y : Site) :
    (∫ σ, prediction ν R y σ ∂ν.val.toMeasure) = 0 := by
  simpa only [mul_one,ν.integral_spinValue] using
    prediction_pair ν y (R := R) (F := fun _ => 1) (fun _ _ _ => rfl)

private theorem cut_pair (h : Entropy.Transfer.Separates ν.val S (shell 0 R) T)
    (hf : SpinLocal S F) (hh : SpinLocal T H) :
    (∫ σ, F σ * H σ ∂ν.val.toMeasure) =
      ∫ σ, recordPrediction ν.val S (shell 0 R) F σ * H σ ∂ν.val.toMeasure := by
  simpa only [mul_one] using Collar.cut_predict ν h hf hh (H := fun _ => 1)
    (fun _ _ _ => rfl)

theorem prediction_inner (hr : 0 < r) (ht : ∀ i ∈ T, r ≤ latticeRadius i)
    (hh : SpinLocal T H) :
    spinCov ν (prediction ν r 0) H = ∫ σ, spinValue σ 0 * H σ ∂ν.val.toMeasure := by
  rw [spinCov, prediction_mean, zero_mul, sub_zero]
  exact (cut_pair ν (separates_shell ν (s := r) (o := 0)
    (fun i hi => by
      rw [Finset.mem_singleton.mp hi, sub_zero, latticeRadius_eq_zero.mpr rfl]
      exact hr)
    (fun i hi => by rw [sub_zero]; exact ht i hi)) (spin_local 0) hh).symm

theorem prediction_outer (hy : R ≤ latticeRadius y) (hs : ∀ i ∈ S, latticeRadius i < R)
    (hf : SpinLocal S F) :
    spinCov ν F (prediction ν R y) = ∫ σ, F σ * spinValue σ y ∂ν.val.toMeasure := by
  let P := recordPrediction ν.val S (shell 0 R) F
  have hp : SpinLocal (shell 0 R) P := recordPrediction_local _ _ _ _
  have h := separates_shell ν (s := R) (o := 0)
    (fun i hi => by rw [sub_zero]; exact hs i hi)
    (B := {y}) (fun i hi => by rw [Finset.mem_singleton.mp hi, sub_zero]; exact hy)
  rw [spinCov, prediction_mean, mul_zero, sub_zero]
  calc
    _ = ∫ σ, P σ * prediction ν R y σ ∂ν.val.toMeasure :=
      (recordPrediction_pair ν.val hf (prediction_local ν R y)).symm
    _ = ∫ σ, P σ * spinValue σ y ∂ν.val.toMeasure := by
      simpa only [mul_comm (P _)] using prediction_pair ν y hp
    _ = _ := (cut_pair ν h hf (spin_local y)).symm

theorem prediction_both (h : r < R) (hr : 0 < r) (hy : R ≤ latticeRadius y) :
    spinCov ν (prediction ν r 0) (prediction ν R y) = spinCorrelation ν y := by
  have hs (i : Site) (hi : i ∈ shell 0 r) : latticeRadius i < R := by
    rw [mem_shell, sub_zero] at hi
    exact hi.trans_lt h
  rw [prediction_outer ν hy hs (prediction_local ν r 0)]
  have he := prediction_inner ν hr (T := {y})
    (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact h.le.trans hy) (spin_local y)
  rw [spinCov, prediction_mean, zero_mul, sub_zero, ν.correlate, sub_zero] at he
  exact he

/-- The sign of a prediction recovers its full first absolute moment. -/
theorem prediction_test (R : ℕ) (y : Site) :
    ∃ H : SpinConfiguration → ℝ, SpinLocal (shell 0 R) H ∧
      (∀ σ, |H σ| = 1) ∧
      (∫ σ, |prediction ν R y σ| ∂ν.val.toMeasure) =
        ∫ σ, spinValue σ y * H σ ∂ν.val.toMeasure := by
  let H (σ : SpinConfiguration) := if 0 ≤ prediction ν R y σ then (1 : ℝ) else -1
  have hH : SpinLocal (shell 0 R) H := fun σ τ he => by
    unfold H
    rw [prediction_local ν R y σ τ he]
  refine ⟨H,hH,fun σ => by unfold H; split <;> simp,?_⟩
  rw [← prediction_pair ν y hH]
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => by
    change |prediction ν R y σ| = prediction ν R y σ * H σ
    unfold H
    split
    · next h => rw [abs_of_nonneg h,mul_one]
    · next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]

end UniqueCFT.Report.Response
end
