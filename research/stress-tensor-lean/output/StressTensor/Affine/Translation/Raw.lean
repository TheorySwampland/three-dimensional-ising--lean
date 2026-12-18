module

public import StressTensor.Affine.Translation.Uncentered

/-! Recover the full mask covariance from the two uncentered physical
experiments, with all magnetic windows or with the empty family. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open Contact (physicalBox)
open UniqueCFT.Observation (averageIncrement)
open UniqueCFT.Entropy (readPattern)

variable {m : ℕ} (ν : CriticalState) (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (R h a : ℝ) (o : Site) (A : Active R h a o) (V : Ward.Variation)

def maskedScore (x : Sample (physicalBox R a)) :=
  score ν (physicalBox R a) (strength ν (width h a)) V.1 V.2
    (Y (physicalBox R a) (strength ν (width h a)) (label (physicalBox R a) (width h a) o) A x)

theorem maskedScore_l2 :
    MemLp (maskedScore ν R h a o A V) 2 (law ν (physicalBox R a)) :=
  Y_score_lp _ _ _ _ _ _ _

theorem rawPair_integral :
    rawPair ν z f R h a o A V =
      ∫ x, maskedScore ν R h a o A V x * magneticSample ν z f R h a x
        ∂law ν (physicalBox R a) := by
  have hi : Integrable (fun x => maskedScore ν R h a o A V x *
      magneticSample ν z f R h a x) (law ν (physicalBox R a)) :=
    (maskedScore_l2 _ _ _ _ _ _ _).integrable_mul (Ward.sample_l2 ν _ _ _)
  rw [Ward.law_integral ν _ hi]
  simp only [maskedScore, Y_report, magneticSample, Ward.sample_spin, rawPair, activeMask]

theorem rawPair_empty :
    rawPair ν z (0 : Fin 0 → RealTest) R h a o A V =
      ∫ x, maskedScore ν R h a o A V x ∂law ν (physicalBox R a) := by
  rw [rawPair_integral]
  simp [magneticSample, Ward.sample, Ward.polynomial_empty]

theorem centered_pair :
    covariance (maskedScore ν R h a o A V) (magneticSample ν z f R h a)
      (law ν (physicalBox R a)) =
    rawPair ν z f R h a o A V -
      rawPair ν z (0 : Fin 0 → RealTest) R h a o A V *
        ∫ x, magneticSample ν z f R h a x ∂law ν (physicalBox R a) := by
  rw [covariance_eq_sub (maskedScore_l2 _ _ _ _ _ _ _) (Ward.sample_l2 _ _ _ _),
    rawPair_integral, rawPair_empty]
  rfl

theorem reveal_pair (j : Label (physicalBox R a) (width h a) o) :
    (Ward.experiment ν (physicalBox R a) (width h a) o z a f).pairing ν j V =
      covariance (averageIncrement (fun Q => maskedScore ν R h a o Q V) j)
        (magneticSample ν z f R h a) (law ν (physicalBox R a)) := by
  let P := Ward.experiment ν (physicalBox R a) (width h a) o z a f
  have he : P.F ∘ Y P.D P.b P.label Finset.univ = magneticSample ν z f R h a := by
    rw [Y_full]
    rfl
  rw [← he]
  rfl

end StressTensor.Affine.Translation
end

