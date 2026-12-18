module

public import StressTensor.Local.Screen.Expect
import Mathlib.Tactic.Ring

/-! Change of a posterior marginal on a finite record. The density
perturbation is defined for every possible pattern and is jointly
continuous in the two reports. It applies also to signed readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing UniqueCFT.Entropy
open UniqueCFT.Transfer (record)

variable (ν : CriticalState) (D : Finset Site) (b b' : Site → ℝ) (I : Finset Site)
    (y y' : Affine.Space D)

/-- The new probability mass minus the old one, relative to the old one. -/
def delta (w : Pattern I) : ℝ :=
  (expect ν D b' y' (patternInd w) - expect ν D b y (patternInd w)) /
    expect ν D b y (patternInd w)

theorem continuous_delta (w : Pattern I) :
    Continuous (fun p : Affine.Space D × Affine.Space D => delta ν D b b' I p.1 p.2 w) :=
  (((continuous_expect ν D b' (patternInd_local w)).comp continuous_snd).sub
    ((continuous_expect ν D b (patternInd_local w)).comp continuous_fst)).div
      ((continuous_expect ν D b (patternInd_local w)).comp continuous_fst)
      (fun p => (expect_pattern_pos ν D b p.1 w).ne')

theorem measurable_delta (w : Pattern I) :
    Measurable (fun p : Affine.Space D × Affine.Space D => delta ν D b b' I p.1 p.2 w) :=
  (continuous_delta ν D b b' I w).measurable

theorem delta_mul (w : Pattern I) :
    delta ν D b b' I y y' w * expect ν D b y (patternInd w) =
      expect ν D b' y' (patternInd w) - expect ν D b y (patternInd w) :=
  div_mul_cancel₀ _ (expect_pattern_pos ν D b y w).ne'

theorem one_add_delta (w : Pattern I) :
    1 + delta ν D b b' I y y' w =
      expect ν D b' y' (patternInd w) / expect ν D b y (patternInd w) := by
  rw [eq_div_iff (expect_pattern_pos ν D b y w).ne', add_mul, one_mul, delta_mul,
    add_sub_cancel]

theorem one_add_delta_pos (w : Pattern I) : 0 < 1 + delta ν D b b' I y y' w := by
  rw [one_add_delta]
  exact div_pos (expect_pattern_pos ν D b' y' w) (expect_pattern_pos ν D b y w)

theorem abs_delta_le {d : ℝ} (h : ∀ F : SpinConfiguration → ℝ, SpinLocal I F →
    (∀ σ, 0 ≤ F σ) → |expect ν D b' y' F - expect ν D b y F| ≤ d * expect ν D b y F)
    (w : Pattern I) : |delta ν D b b' I y y' w| ≤ d := by
  have hp := expect_pattern_pos ν D b y w
  rw [delta, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact h _ (patternInd_local w) (patternInd_nonneg w)

/-- Expansion of the posterior expectation in the finite record basis. -/
theorem expect_table (u : Pattern I → ℝ) :
    expect ν D b y (fun σ => u (readPattern I σ)) =
      ∑ w, u w * expect ν D b y (patternInd w) := by
  have he (σ : SpinConfiguration) :
      u (readPattern I σ) * likelihood D b y σ =
        ∑ w, u w * (patternInd w σ * likelihood D b y σ) := by
    rw [Finset.sum_eq_single_of_mem (readPattern I σ) (Finset.mem_univ _)]
    · have hs : σ ∈ cylinder (readPattern I σ) := rfl
      simp [patternInd, hs]
    · intro w _ hw
      have hs : σ ∉ cylinder w := fun h => hw (Eq.symm h)
      simp [patternInd, hs]
  have hi (w : Pattern I) :
      Integrable (fun σ => u w * (patternInd w σ * likelihood D b y σ)) ν.val.toMeasure := by
    have h : SpinLocal (I ∪ D) (fun σ => patternInd w σ * likelihood D b y σ) :=
      ((patternInd_local w).mono Finset.subset_union_left).mul
        ((likelihood_local D b y).mono Finset.subset_union_right)
    exact (h.integrable ν.val).const_mul _
  simp only [expect, he]
  rw [integral_finsetSum _ (fun w _ => hi w), Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_const_mul, mul_div_assoc]

theorem expect_sub_eq_delta_table (u : Pattern I → ℝ) :
    expect ν D b' y' (fun σ => u (readPattern I σ)) -
      expect ν D b y (fun σ => u (readPattern I σ)) =
      ∑ w, delta ν D b b' I y y' w * expect ν D b y (patternInd w) * u w := by
  rw [expect_table, expect_table, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [delta_mul]
  ring

/-- On every signed spin reading of the record, the difference is exactly
the original expectation with a single bounded density perturbation. -/
theorem expect_sub_eq_delta {F : SpinConfiguration → ℝ} (hF : SpinLocal I F) :
    expect ν D b' y' F - expect ν D b y F =
      expect ν D b y (fun σ => delta ν D b b' I y y' (readPattern I σ) * F σ) := by
  let u : Pattern I → ℝ := record F
  have he : F = fun σ => u (readPattern I σ) := funext fun σ => (hF.factor σ).symm
  rw [he, expect_sub_eq_delta_table, expect_table ν D b I y (fun w => delta ν D b b' I y y' w * u w)]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact mul_right_comm _ _ _

theorem delta_centered :
    expect ν D b y (fun σ => delta ν D b b' I y y' (readPattern I σ)) = 0 := by
  have h := expect_sub_eq_delta ν D b b' I y y' (F := fun _ => 1)
    (fun _ _ _ => rfl)
  simpa only [expect_one, sub_self, mul_one] using h.symm

end StressTensor.Local.Screen
end
