module

public import StressTensor.Affine.Translation.Linear
import Mathlib.Algebra.Order.BigOperators.Expect

/-! The covariance of a single centered reveal increment is bounded
by two deterministic-mask covariances. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation
open UniqueCFT.Report.Response (size)
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {C : ℝ}

theorem covariance_priority {L : Finset ι → Ω → ℝ} {F : Ω → ℝ}
    (i : ι) (hL : ∀ A, MemLp (L A) 2 μ) (hF : MemLp F 2 μ)
    (h : ∀ A, |covariance (L A) F μ| ≤ C) :
    |covariance (averageIncrement L i) F μ| ≤ 2*C := by
  let : Nonempty (Priority ι) := ⟨Fintype.equivFin ι⟩
  have hl (π : Priority ι) : MemLp (cellIncrement L i (π.predecessors i)) 2 μ :=
    (hL _).sub (hL _)
  rw [averageIncrement_eq_smul_sum, covariance_smul_left, covariance_sum_left hl hF]
  rw [← div_eq_inv_mul, ← Fintype.expect_eq_sum_div_card]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun π _ => ?_)
  rw [cellIncrement, covariance_sub_left (hL _) (hL _) hF, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

variable {D : Finset Site} {ν : CriticalState} {b : Site → ℝ} {S : Finset ↥D}
    {F : Sample D → ℝ} {K s B P : ℝ} {v : Point 2}

theorem sampleScore_integral (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D)
    (u : Site → Point 2) :
    (∫ x, sampleScore ν b S u x ∂law ν D) =
      ∫ σ, meanScore ν D b u 0 S σ ∂ν.val.toMeasure := by
  rw [Ward.law_integral ν D ((sampleScore_l2 ν b S u).integrable (by norm_num))]
  simp only [sampleScore, observation, signal_read, meanScore_pair, report, Ward.noise]

def scoreCov (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D)
    (F : Sample D → ℝ) (hF : MemLp F 2 (law ν D)) : (Site → Point 2) →ₗ[ℝ] ℝ where
  toFun u := covariance (sampleScore ν b S u) F (law ν D)
  map_add' u w := by
    have he : sampleScore ν b S (u+w) = sampleScore ν b S u + sampleScore ν b S w := by
      funext x
      simpa only [add_zero, sampleScore, Pi.add_apply] using
        score_add ν D b u 0 w 0 (observation b S x)
    rw [he]
    exact covariance_add_left (sampleScore_l2 ν b S u) (sampleScore_l2 ν b S w) hF
  map_smul' c u := by
    have he : sampleScore ν b S (c • u) = c • sampleScore ν b S u := by
      funext x
      simpa only [smul_zero, sampleScore, Pi.smul_apply, smul_eq_mul] using
        score_smul ν D b u 0 c (observation b S x)
    rw [he, covariance_smul_left, RingHom.id_apply, smul_eq_mul]

theorem translation_cov (hs : 0 < s) (hK : 0 ≤ K) (hv : ∀ i, |v i| ≤ K*s)
    (hF : MemLp F 2 (law ν D)) (hP : |∫ x, F x ∂law ν D| ≤ P)
    (h : ∀ i, |∫ x, sampleScore ν b S (translation s i) x * F x ∂law ν D| ≤ C)
    (hb : ∀ i, size ν (meanScore ν D b (translation s i) 0 S) ≤ B) :
    |covariance (sampleScore ν b S (fun _ => v)) F (law ν D)| ≤ 3*K*(C+B*P) := by
  refine constant_speed hs hK hv (scoreCov ν b S F hF) (fun i => ?_)
  change |covariance (sampleScore ν b S (translation s i)) F (law ν D)| ≤ C+B*P
  rw [covariance_eq_sub (sampleScore_l2 _ _ _ _) hF, sampleScore_integral]
  refine (abs_sub _ _).trans (add_le_add (h i) ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_integral_le_integral_abs.trans (hb i)) hP (abs_nonneg _)
    ((UniqueCFT.Report.Response.size_nonneg _ _).trans (hb i))

theorem reveal_cov (label : ↥D → ι) (i : ι) (u : Site → Point 2)
    (hF : MemLp F 2 (law ν D))
    (h : ∀ A, |covariance (sampleScore ν b (visible D label A) u) F (law ν D)| ≤ C) :
    |covariance (increment ν D b u 0 label i) F (law ν D)| ≤ 2*C :=
  covariance_priority i (fun A => sampleScore_l2 ν b (visible D label A) u) hF h

end StressTensor.Affine.Translation
end
