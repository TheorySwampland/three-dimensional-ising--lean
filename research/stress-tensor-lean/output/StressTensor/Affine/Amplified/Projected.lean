module

public import StressTensor.Affine.Amplified.Overlap
public import StressTensor.Affine.Amplified.Split
public import StressTensor.Affine.Replica.Distribution
public import StressTensor.Affine.Translation.Input

/-! Common moment budget for the two orthogonal report components.
The sole high-frequency hypothesis is on the ambient discarded signal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Amplified

open QFTModel.Ising3D UniqueCFT.Overlap UniqueCFT.Observation.Mixture
open StressTensor.Affine.Translation (Input)
open scoped RealInnerProductSpace

theorem input_of_moment (ν : CriticalState) {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s M : ℝ), 1 ≤ s → 1 ≤ M →
      ∀ (D : Finset Site) (b : Site → ℝ), (D.card : ℝ) ≤ M ^ 3 * s ^ 3 →
        (∀ i ∈ D, b i ^ 2 ≤ d / varianceScale ν s) →
        ∀ {κ : Type} [DecidableEq κ] (π : ↥D → κ) {t J : ℝ}, Replica.moment ν π b t ≤ J →
          Input (prior ν D) (exterior (lowSplit π) (signal D b))
            (interiorSignal (lowSplit π) (signal D b)) t (Real.exp (K * M ^ 6)) J := by
  obtain ⟨K, hK, hk⟩ := exists_block_moments.{0} ν hd (show (1 : ℝ) ≤ 4 by norm_num)
  obtain ⟨L, _, hl⟩ := exists_grid_bound ν hd (show (0 : ℝ) < 2 by norm_num)
  refine ⟨max K L, hK.trans_le (le_max_left _ _), ?_⟩
  intro s M hs hM D b hv hb κ _ π t J hh
  have hf := retained_inner π
  obtain ⟨hp, hn⟩ := hk s M hs hM D b hv hb π (Local.retained (lowSplit π)) hf
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left K L)
    (show 0 ≤ M ^ 6 by positivity))
  have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right K L)
    (show 0 ≤ M ^ 6 by positivity))
  refine ⟨hp.mono h₁, hn.mono h₁, ?_, ?_⟩
  · exact (overlap_block_le π (Local.retained (lowSplit π)) hf (prior ν D) (signal D b)
      zero_le_two).trans ((hl s M hs hM D b hv hb).trans h₂)
  · simpa only [interiorSignal, split_snd_inner, Replica.moment] using hh

end StressTensor.Affine.Amplified
end
