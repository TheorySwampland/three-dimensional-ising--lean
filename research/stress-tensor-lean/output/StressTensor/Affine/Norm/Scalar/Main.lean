module

public import StressTensor.Affine.Norm.Scalar.Coefficient
import StressTensor.Affine.Posterior.Weighted
import StressTensor.Affine.Posterior.Main
import UniqueCFT.Observation.MixtureConditionalInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar tensor estimate follows from the small-dose theorem for
the original critical-state marginal. Exterior weights are allowed to
depend on extra randomness under a common observation coupling. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm.Scalar

open MeasureTheory Filter QFTModel.Ising3D UniqueCFT.Transfer
open UniqueCFT.Overlap UniqueCFT.Observation UniqueCFT.Observation.Mixture
open Amplified (mask select_signal mask_sq_le)
open ProbabilityTheory (stdGaussian)

variable {D : Finset Site}

theorem component (b γ : Site → ℝ) (B : Finset ↥D) (ω : State D) (i : ↥D) :
    select B (direction D b 0 γ ω) 0 i = γ i.val * innerSignal D b B ω i := by
  by_cases hi : i ∈ B
  · simp [innerSignal, direction, signal, record, rawDirection, rawSignal, change, hi]
    ring
  · simp [innerSignal, hi]

private theorem amplify (b : Site → ℝ) (B : Finset ↥D) :
    (fun ω => amplification 4 • ((8:ℝ) • innerSignal D b B ω)) =
      signal D (fun i => amplification 4 * 8 * mask B b i) := by
  funext ω
  ext i
  simp only [innerSignal, select_signal]
  simp only [signal, record, rawSignal, PiLp.smul_apply,
    WithLp.ofLp_toLp, smul_eq_mul]
  ring

theorem bounded (ν : CriticalState) (d : ℝ) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ, 0 < l → l ≤ δ → Bound ν d l := by
  let A := amplification 4 * 8
  have hA : 0 < A := mul_pos (zero_lt_one.trans
    (amplification_gt_one (by norm_num : (0:ℝ) < 4))) (by norm_num)
  obtain ⟨c, K, hc, hK, h⟩ := Posterior.small_dose ν hd (by norm_num : (0:ℝ) < 1)
  obtain ⟨δ, hδ, hsmall⟩ := small_relative_weight ν
    (mul_pos (sq_pos_of_pos hA) hd) hc
  refine ⟨min δ 1, lt_min hδ one_pos, fun l hl hl' H hH => ?_⟩
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨H^2 * Real.sqrt (4*K), by positivity, ?_⟩
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/l))]
    with s hs hs'
  intro D b hb x T γ hγ _ Y _ ρ _ U hu w hw
  let B := patch D s l x
  have hl₁ : 1 ≤ l*s := ((div_le_iff₀ hl).mp hs').trans_eq (mul_comm _ _)
  have hl₂ : l*s ≤ (s : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _)
    (hl'.trans (min_le_right _ _))
  have hm := hsmall (l*s) s hl₁ (mul_le_mul_of_nonneg_right
    (hl'.trans (min_le_left _ _)) (Nat.cast_nonneg _))
  have hb' (i : Site) : (A * mask B b i)^2 ≤ c / varianceScale ν (l*s) := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left ((mask_sq_le _ _ i).trans (hb i)) (sq_nonneg A)).trans
      (by rw [← mul_div_assoc]; exact hm)
  have hsupp (i : Site) (hi : A * mask B b i ≠ 0) :=
    Posterior.patch_support b s l x i (right_ne_zero_of_mul hi)
  have ha := hs D b hb B T (l*s) hl₁ hl₂ x (fun i => A * mask B b i) hb' hsupp
  have h₂ := Posterior.reweight hu hw ha
  have h₄ := (conditional_rpowBound_of_amplified ρ _ (fun ω => (8:ℝ) • innerSignal D b B ω)
    (hw.posterior_measurable hu.measurable) hw.posterior_nonneg hw.total
    (K := 4*K) (by norm_num : (1:ℝ) ≤ 4) (by rw [amplify]; exact h₂)).1
  exact coefficient_of_fourth (hw.posterior_measurable hu.measurable)
    (γ := fun i : ↥D => γ i.val) (component b γ B) (fun i => hγ i.val)
    hH.le (by positivity) h₄

end StressTensor.Affine.Norm.Scalar
end
