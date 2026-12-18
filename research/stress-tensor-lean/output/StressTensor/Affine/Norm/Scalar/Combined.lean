module

public import StressTensor.Affine.Norm.Scalar.Global
public import StressTensor.Affine.Norm.Main
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous signal displacement and amplitude change. The two
costs are homogeneous in their respective bounds and may vanish. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open Filter QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open UniqueCFT.Overlap UniqueCFT.Observation

theorem combined_bound (ν : CriticalState) {dmax : ℝ} (hd : 0 < dmax) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M →
      ∀ (o : Site) (D : Finset Site), (∀ i ∈ D, (latticeRadius (i-o) : ℝ) ≤ M*s) →
      ∀ b : Site → ℝ, (∀ i, b i ^ 2 ≤ dmax / varianceScale ν s) →
      ∀ (T : Finset ↥D) (L H : ℝ), 0 ≤ L → 0 ≤ H →
      ∀ (u : Site → Point 2) (γ : Site → ℝ),
        (∀ i, (latticeRadius (i-o) : ℝ) ≤ (M+1)*s → ∀ d, |u i d| ≤ L*s) →
        (∀ i j, (latticeRadius (i-o) : ℝ) ≤ (M+1)*s →
          (latticeRadius (j-o) : ℝ) ≤ (M+1)*s →
          ∀ d, |u i d - u j d| ≤ L*latticeRadius (i-j)) →
        (∀ i ∈ D, |γ i| ≤ H) →
        L2Bound (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0))
          (score ν D b u γ) (C*M^3*(L+H)) := by
  obtain ⟨C, hC, h⟩ := global_bound ν hd
  obtain ⟨B, hB, k⟩ := Scalar.global_bound ν hd
  refine ⟨max C B, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [h, k] with s hs ks
  intro M hM o D hD b hb T L H hL hH u γ hu hdiff hγ
  have h₁ := hs M hM o D hD b hb T L hL u hu hdiff
  have h₂ := ks M hM o D hD b hb T H hH γ hγ
  refine ((h₁.add h₂).mono ?_).congr (.of_forall fun y => ?_)
  · have hm : 0 ≤ M^3 := pow_nonneg (zero_le_one.trans hM) _
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hm) hL)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hm) hH)
  · simpa only [add_zero, zero_add] using (score_add ν D b u 0 0 γ y).symm

end StressTensor.Affine.Norm
end
