module

public import StressTensor.Local.Screen.Perturbation
public import UniqueCFT.Lattice.Signed.Prediction
import Mathlib.Tactic.Ring

/-! Reweighting by a common positive interior likelihood preserves the
conditional law given the separator. Both exterior likelihoods can be
arbitrary real spin readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open MeasureTheory QFTModel.Ising3D UniqueCFT
open UniqueCFT.Mixing UniqueCFT.Entropy
open UniqueCFT.Entropy.Transfer (Separates pair pair_nonneg col_pair)

variable (ν : CriticalState) {A W B : Finset Site} {S F O : SpinConfiguration → ℝ}

theorem prediction_pos (A W : Finset Site) (hs : ∀ σ, 0 < S σ) (σ : SpinConfiguration) :
    0 < recordPrediction ν.val A W S σ := by
  let w := readPattern W σ
  have hp : 0 < ∑ a, pair ν.val A W a w :=
    (Report.pattern_positive ν w).trans_eq (col_pair ν.val A w).symm
  obtain ⟨a, ha⟩ : ∃ a, 0 < pair ν.val A W a w := by
    by_contra! h
    exact hp.not_ge (Finset.sum_nonpos fun a _ => h a)
  exact div_pos (Finset.sum_pos'
    (fun a _ => mul_nonneg (pair_nonneg ν.val a w) (hs (extendSpin A a)).le)
    ⟨a, Finset.mem_univ _, mul_pos ha (hs _)⟩) (Report.pattern_positive ν w)

/-- Prediction after tilting by the common report on the test side. -/
def prediction (A W : Finset Site) (S F : SpinConfiguration → ℝ) (σ : SpinConfiguration) : ℝ :=
  recordPrediction ν.val A W (fun τ => F τ * S τ) σ / recordPrediction ν.val A W S σ

theorem prediction_local (A W : Finset Site) (S F : SpinConfiguration → ℝ) :
    SpinLocal W (prediction ν A W S F) :=
  fun σ τ h => congrArg₂ (· / ·)
    (recordPrediction_local ν.val A W _ σ τ h) (recordPrediction_local ν.val A W S σ τ h)

/-- Arbitrary testing on the other side of a separating record. -/
theorem prediction_pair (hsep : Separates ν.val A W B) (hw : W ⊆ B)
    (hF : SpinLocal A F) (hS : SpinLocal A S) (hs : ∀ σ, 0 < S σ) (hO : SpinLocal B O) :
    (∫ σ, F σ * S σ * O σ ∂ν.val.toMeasure) =
      ∫ σ, prediction ν A W S F σ * S σ * O σ ∂ν.val.toMeasure := by
  let K := prediction ν A W S F
  have hk : SpinLocal B K := (prediction_local ν A W S F).mono hw
  have he (σ : SpinConfiguration) :
      recordPrediction ν.val A W (fun τ => F τ * S τ) σ * O σ =
        recordPrediction ν.val A W S σ * (K σ * O σ) := by
    have ht : K σ * recordPrediction ν.val A W S σ =
        recordPrediction ν.val A W (fun τ => F τ * S τ) σ :=
      div_mul_cancel₀ _ (prediction_pos ν A W hs σ).ne'
    rw [← ht, mul_comm (K σ), mul_assoc]
  refine (recordPrediction_separated ν hsep (hF.mul hS) hO).symm.trans ?_
  simp only [he]
  refine (recordPrediction_separated ν hsep hS (hk.mul hO)).trans ?_
  exact integral_congr_ae (.of_forall fun σ => by dsimp only [K]; ring)

variable {D : Finset Site} {b c : Site → ℝ} {y z : Affine.Space D}

theorem expect_prediction_mul (hsep : Separates ν.val A W B) (hw : W ⊆ B)
    (hF : SpinLocal A F) (hS : SpinLocal A S) (hs : ∀ σ, 0 < S σ) (hO : SpinLocal B O)
    (he : ∀ σ, likelihood D b y σ = S σ * O σ)
    {G : SpinConfiguration → ℝ} (hG : SpinLocal B G) :
    expect ν D b y (fun σ => G σ * F σ) =
      expect ν D b y (fun σ => G σ * prediction ν A W S F σ) := by
  have hx := prediction_pair ν hsep hw hF hS hs (hG.mul hO)
  have hr (f : SpinConfiguration → ℝ) (σ : SpinConfiguration) :
      G σ * f σ * likelihood D b y σ = f σ * S σ * (G σ * O σ) := by
    rw [he]
    ring
  simp only [expect, hr, hx]

theorem expect_prediction (hsep : Separates ν.val A W B) (hw : W ⊆ B)
    (hF : SpinLocal A F) (hS : SpinLocal A S) (hs : ∀ σ, 0 < S σ) (hO : SpinLocal B O)
    (he : ∀ σ, likelihood D b y σ = S σ * O σ) :
    expect ν D b y F = expect ν D b y (prediction ν A W S F) := by
  simpa only [one_mul] using expect_prediction_mul ν hsep hw hF hS hs hO he
    (G := fun _ => 1) (fun _ _ _ => rfl)

/-- A record perturbation tested against any signed observable on one side.
Only the common likelihood on that side enters the conditional kernel. -/
theorem delta_of_factor (hsep : Separates ν.val A W B) (hw : W ⊆ B)
    (hF : SpinLocal A F) (hS : SpinLocal A S) (hs : ∀ σ, 0 < S σ) (hO : SpinLocal B O)
    (he : ∀ σ, likelihood D b y σ = S σ * O σ) {O' : SpinConfiguration → ℝ}
    (hO' : SpinLocal B O') (he' : ∀ σ, likelihood D c z σ = S σ * O' σ) :
    expect ν D c z F - expect ν D b y F =
      expect ν D b y (fun σ => delta ν D b c W y z (readPattern W σ) * F σ) := by
  have hd : SpinLocal W (fun σ => delta ν D b c W y z (readPattern W σ)) :=
    fun σ τ h => congrArg (delta ν D b c W y z) (Transfer.reads_pattern W σ τ h)
  rw [expect_prediction ν hsep hw hF hS hs hO' he',
    expect_prediction ν hsep hw hF hS hs hO he,
    expect_sub_eq_delta ν D b c W y z (prediction_local ν A W S F)]
  exact (expect_prediction_mul ν hsep hw hF hS hs hO he (hd.mono hw)).symm

end StressTensor.Local.Screen
end
