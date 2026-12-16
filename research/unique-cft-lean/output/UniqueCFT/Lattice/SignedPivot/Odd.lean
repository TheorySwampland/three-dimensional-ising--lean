module

public import UniqueCFT.Lattice.SignedPivot.Reading
public import UniqueCFT.Lattice.Mixing.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Taking odd parts costs nothing for a prediction of an odd test.
Duality handles all record values at once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

variable {S T : Finset Site} {F G H : SpinConfiguration → ℝ} {m : ℕ}

def oddPart (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :=
  (F σ - F (fun i => !σ i)) / 2

lemma odd_local (lf : SpinLocal S F) : SpinLocal S (oddPart F) :=
  fun σ τ he => congrArg (· / 2) ((lf.sub lf.reversal) σ τ he)

lemma odd_le (hf : ∀ σ, |F σ| ≤ 1) (σ : SpinConfiguration) :
    |oddPart F σ| ≤ 1 := by
  rw [oddPart, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),
    div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (by norm_num))

lemma odd_self (h : ∀ σ, F (fun i => !σ i) = -F σ) : oddPart F = F := by
  funext σ
  rw [oddPart, h]
  ring

lemma odd_pair (ν : CriticalState) (lf : SpinLocal S F) (lh : SpinLocal T H) :
    (∫ σ, F σ * oddPart H σ ∂ν.val.toMeasure) =
      ∫ σ, oddPart F σ * H σ ∂ν.val.toMeasure := by
  have he := (lf.product lh.reversal).integral_reversal ν
  simp only [Bool.not_not] at he
  simp only [oddPart, ← mul_div_assoc, div_mul_eq_mul_div, mul_sub, sub_mul, integral_div]
  rw [integral_sub ((lf.product lh).integrable ν.val)
      ((lf.product lh.reversal).integrable ν.val),
    integral_sub ((lf.product lh).integrable ν.val)
      ((lf.reversal.product lh).integrable ν.val), he]

theorem odd_prediction (ν : CriticalState) (lf : SpinLocal S F)
    (hf : ∀ σ, F (fun i => !σ i) = -F σ)
    {g : Fin m → SpinConfiguration → ℝ} (lg : ∀ i, SpinLocal T (g i))
    (c : Fin m → ℝ) {δ : ℝ}
    (h : ∀ H, SpinLocal T H → (∀ σ, |H σ| ≤ 1) →
      |(∫ σ, F σ * H σ ∂ν.val.toMeasure) -
        ∑ i, c i * ∫ σ, g i σ * H σ ∂ν.val.toMeasure| ≤ δ) :
    (∫ σ, |recordPrediction ν.val S T F σ - ∑ i, c i * oddPart (g i) σ|
      ∂ν.val.toMeasure) ≤ δ := by
  let D σ := recordPrediction ν.val S T F σ - ∑ i, c i * oddPart (g i) σ
  let Y σ := if 0 ≤ D σ then (1 : ℝ) else -1
  have ld : SpinLocal T D :=
    (recordPrediction_local ν.val S T F).sub (fun σ τ he =>
      Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (odd_local (lg i) σ τ he))
  have ly : SpinLocal T Y := by
    intro σ τ he
    simp only [Y, ld σ τ he]
  have hy (σ : SpinConfiguration) : |Y σ| ≤ 1 := by unfold Y; split <;> norm_num
  have hv (σ : SpinConfiguration) : |D σ| = recordPrediction ν.val S T F σ * Y σ -
      ∑ i, c i * (oddPart (g i) σ * Y σ) := by
    have hp : |D σ| = D σ * Y σ := by
      unfold Y
      split_ifs with hs
      · rw [abs_of_nonneg hs, mul_one]
      rw [abs_of_neg (lt_of_not_ge hs), mul_neg_one]
    rw [hp]
    simp only [D, sub_mul, Finset.sum_mul, mul_assoc]
  have hi (i : Fin m) : Integrable (fun σ => c i * (oddPart (g i) σ * Y σ)) ν.val.toMeasure :=
    (((odd_local (lg i)).mul ly).integrable ν.val).const_mul _
  have hb := h (oddPart Y) (odd_local ly) (odd_le hy)
  rw [odd_pair ν lf ly, odd_self hf] at hb
  simp_rw [fun i => odd_pair ν (lg i) ly] at hb
  change (∫ σ, |D σ| ∂ν.val.toMeasure) ≤ δ
  simp_rw [hv]
  rw [integral_sub (((recordPrediction_local ν.val S T F).mul ly).integrable ν.val)
      (integrable_finsetSum _ fun i _ => hi i),
    recordPrediction_pair ν.val lf ly, integral_finsetSum _ fun i _ => hi i]
  simp_rw [integral_const_mul]
  exact (le_abs_self _).trans hb

end UniqueCFT.SignedPivot
end
