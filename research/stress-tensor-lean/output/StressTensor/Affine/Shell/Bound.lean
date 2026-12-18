module

public import StressTensor.Affine.Shell.Basic
import StressTensor.Spin.Shift

/-! Uniform costs of moving the measured spin while keeping the
conditioning surface fixed. Testing against one surface pattern cancels
its probability exactly, without any uniform lower bound on that mass. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Shell

open MeasureTheory QFTModel.Ising3D UniqueCFT UniqueCFT.Mixing UniqueCFT.Entropy
open UniqueCFT.Transfer (shell mem_shell)
open UniqueCFT.Report.Response (arm arm_pos arm_anti size spin_local spin_abs)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

theorem pred_pattern (ν : CriticalState) (o : Site) (L : ℕ) (x : Site)
    (σ : SpinConfiguration) :
    (∫ τ, spinValue τ x * patternInd (readPattern (shell o L) σ) τ ∂ν.val.toMeasure) =
      pred ν o L x σ * ν.val.toMeasure.real (cylinder (readPattern (shell o L) σ)) := by
  let w := readPattern (shell o L) σ
  have he (τ : SpinConfiguration) :
      pred ν o L x τ * patternInd w τ = pred ν o L x σ * patternInd w τ := by
    by_cases h : τ ∈ cylinder w
    · rw [pred, recordPrediction, show readPattern (shell o L) τ = w from h]
      rfl
    simp [patternInd, h]
  rw [← pred_pair ν x (patternInd_local w)]
  simp only [he, integral_const_mul]
  exact congrArg (pred ν o L x σ * ·) (patternInd_mean ν w)

theorem pred_abs_le_one (ν : CriticalState) (o : Site) (L : ℕ) (x : Site)
    (σ : SpinConfiguration) : |pred ν o L x σ| ≤ 1 :=
  recordMean_abs_le ν.val {x} (shell o L) (fun τ => spinValue τ x)
    (fun τ => (spin_abs τ x).le) _

theorem center_bound (ν : CriticalState) :
    ∃ K > 0, ∀ (o : Site) (L : ℕ) (σ : SpinConfiguration), 0 < L →
      |pred ν o L o σ| ≤ K * arm ν L := by
  obtain ⟨b, K, _, hk, h⟩ := Spin.predicted_bound ν
  refine ⟨max K (arm ν b)⁻¹, lt_max_of_lt_left hk, fun o L σ _ => ?_⟩
  have hp := arm_pos ν L
  rcases le_total b L with hl | hl
  · exact (h L hl o σ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  refine (pred_abs_le_one ν o L o σ).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le))
  rw [le_inv_mul_iff₀ (arm_pos ν b), mul_one]
  exact arm_anti ν hl

/-- The same constants work for every spin pattern on the common shell. -/
theorem bounds (ν : CriticalState) :
    ∃ (b : ℕ) (C ζ : ℝ), 2 ≤ b ∧ 0 < C ∧ 0 < ζ ∧
      (∀ (o : Site) (L : ℕ) (σ : SpinConfiguration), 0 < L →
        |pred ν o L o σ| ≤ C * arm ν L) ∧
      ∀ (o x : Site) (L r : ℕ), 0 < r → b * r ≤ L → latticeRadius (x - o) ≤ r →
        ∀ σ, |pred ν o L x σ - pred ν o L o σ| ≤ C * ((r : ℝ) / L) ^ ζ * arm ν L := by
  obtain ⟨b, C, ζ, _, hc, hz, hs⟩ := Spin.shift ν
  obtain ⟨K, _, hk⟩ := center_bound ν
  refine ⟨max 2 b, max C K, ζ, le_max_left _ _, lt_max_of_lt_left hc, hz,
    fun o L σ h => (hk o L σ h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (arm_pos ν L).le), ?_⟩
  intro o x L r hr hL hx σ
  let w := readPattern (shell o L) σ
  have hw := Report.pattern_positive ν w
  have he := hs r L hr ((Nat.mul_le_mul_right r (le_max_right _ _)).trans hL)
    o x hx _ _ (patternInd_local w) (fun i hi => (mem_shell.mp hi).ge)
  have hi (y : Site) :
      Integrable (fun τ => spinValue τ y * patternInd w τ) ν.val.toMeasure :=
    ((spin_local y).product (patternInd_local w)).integrable ν.val
  simp only [sub_mul, integral_sub (hi o) (hi x)] at he
  have hsize : size ν (patternInd w) = ν.val.toMeasure.real (cylinder w) := patternInd_abs ν w
  rw [pred_pattern ν o L o σ, pred_pattern ν o L x σ, hsize] at he
  rw [← sub_mul, abs_mul, abs_of_pos hw, abs_sub_comm] at he
  exact (le_of_mul_le_mul_right he hw).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (arm_pos ν L).le)

end StressTensor.Affine.Shell
end
