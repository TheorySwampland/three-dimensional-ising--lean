module

public import StressTensor.Local.Exterior
public import StressTensor.Affine.Exchange.Finite
import UniqueCFT.Observation.PriorityBound
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Uniform priority averaging preserves the exterior estimate on a
precision column. No extra factor occurs from the number of priorities. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open QFTModel.Ising3D MeasureTheory QFTInfra.Foundation Finset
open UniqueCFT.Entropy UniqueCFT.Mixing UniqueCFT.Observation
open UniqueCFT.Entropy.Transfer (pair)
open StressTensor.Affine (Space State prior signal meanScore meanScore_local)
open StressTensor.Affine.Exchange (column column_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ν : CriticalState} {D I T : Finset Site} {G : SpinConfiguration → ℝ}
    {c : Finset κ → Site → ℝ} {C ε A B : ℝ} {u : Site → Point 2}

/-- Move an exterior pairing through the priority average before
taking absolute values. The cancellation within each order is retained. -/
theorem weighted_average_le {L : Finset κ → SpinConfiguration → ℝ}
    (j : κ) (hl : ∀ Q, SpinLocal D (L Q)) (hg : SpinLocal T G)
    (h : ∀ Q, j ∉ Q →
      |(∫ σ, L (insert j Q) σ * G σ ∂ν.val.toMeasure) -
       (∫ σ, L Q σ * G σ ∂ν.val.toMeasure)| ≤ B) :
    |∫ σ, averageIncrement L j σ * G σ ∂ν.val.toMeasure| ≤ B := by
  let : Nonempty (Priority κ) := ⟨Fintype.equivFin κ⟩
  have hi (Q) := ((hl Q).product hg).integrable ν.val
  simp_rw [averageIncrement_apply, expect_mul, cellIncrement, Pi.sub_apply, sub_mul]
  rw [integral_finite_average (X := fun π : Priority κ => fun σ =>
    L (insert j (π.predecessors j)) σ * G σ - L (π.predecessors j) σ * G σ)
      (fun π => (hi _).sub (hi _))]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun π _ => ?_)
  rw [integral_sub (hi _) (hi _)]
  exact h _ (π.notMem_predecessors j)

/-- A precision column paired against a signed exterior observable. -/
theorem column_le (j : κ) (hg : SpinLocal T G) (hC : 0 ≤ C)
    (ho : CrossRatioBound (pair ν.val D T) C)
    (hu : ∀ Q, j ∉ Q → Upgrade D I (c Q) (c (insert j Q)))
    (hb : ∀ Q, j ∉ Q → Screen.Screened ν D (c Q) I T ε)
    (hs : ∀ Q, j ∉ Q →
      L2Bound (reportLaw (prior ν D) (signal D (c (insert j Q))))
        (Affine.score ν D (c (insert j Q)) u 0) A) :
    |∫ σ, column ν D c j u σ * G σ ∂ν.val.toMeasure| ≤
      A * C * ε * ∫ σ, |G σ| ∂ν.val.toMeasure := by
  rw [column_apply]
  exact weighted_average_le j (fun Q => meanScore_local ν D (c Q) u 0 _) hg
    fun Q hj => (hu Q hj).mean_score_le hg hC ho (hb Q hj) (hs Q hj)

/-- At fixed aspect ratio the comparison constant is uniform in every
choice of support, signed test, update order and precision schedule. -/
theorem exists_column_le (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (o : Site) (R : ℕ), b ≤ R → ∀ D T : Finset Site,
      (∀ i ∈ D, latticeRadius (i - o) ≤ k * R) →
      (∀ i ∈ D, ∀ t ∈ T, R ≤ latticeRadius (t - i)) →
      ∀ (G : SpinConfiguration → ℝ), SpinLocal T G →
      ∀ (I : Finset Site) (j : κ) (c : Finset κ → Site → ℝ) (u : Site → Point 2) (ε A : ℝ),
      (∀ Q, j ∉ Q → Upgrade D I (c Q) (c (insert j Q))) →
      (∀ Q, j ∉ Q → Screen.Screened ν D (c Q) I T ε) →
      (∀ Q, j ∉ Q →
        L2Bound (reportLaw (prior ν D) (signal D (c (insert j Q))))
          (Affine.score ν D (c (insert j Q)) u 0) A) →
      |∫ σ, column ν D c j u σ * G σ ∂ν.val.toMeasure| ≤
        A * C * ε * ∫ σ, |G σ| ∂ν.val.toMeasure := by
  obtain ⟨b, C, hb, hC, h⟩ := UniqueCFT.Transfer.exists_pair_odds ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro o R hR D T hd ht G hg I j c u ε A hu hs ha
  exact column_le j hg (zero_le_one.trans hC) (h o R hR D T hd ht) hu hs ha

end StressTensor.Local
end
