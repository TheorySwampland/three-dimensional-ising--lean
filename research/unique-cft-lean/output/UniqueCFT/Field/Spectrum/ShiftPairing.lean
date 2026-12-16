module

public import UniqueCFT.Field.Spectrum.Paley
public import UniqueCFT.Field.Spectrum.Minkowski

/-! Inserting one strictly positive Euclidean time gap between arbitrary
ordered source blocks corresponds to one real-time Schwartz packet in
the given Wightman representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open scoped SchwartzMap FourierTransform Real InnerProductSpace

variable {d n m : ℕ} [NeZero d] {E : Euclidean d} {R : WightmanFamily d}

theorem Matches.representative {f : Source d n} {φ : Test d n} (hf : Matches f φ) :
    section43FourierLaplaceRepresentative d n ⟨f.f,f.ordered⟩
      (section43FrequencyRepresentative d n φ) := by
  obtain ⟨F,hF,hq⟩ := section43FourierLaplaceTransformComponent_has_representative
    d n f.f f.ordered f.compact
  exact section43FrequencyRepresentative_is_fourierLaplaceRepresentative_of_quotient_eq
    d n φ ⟨f.f,f.ordered⟩ F hF (hf.trans hq.symm)

theorem Pair.shift_pairing (h : Pair E R)
    {f : Source d n} {g : Source d (m+1)} {φ : Test d n} {ψ : Test d (m+1)}
    (hf : Matches f φ) (hg : Matches g ψ) {t : ℝ} (ht : 0 < t) :
    (toOS E).S (n + (m+1)) (ZeroDiagonalSchwartz.ofClassical
      (f.f.osConjTensorProduct (timeShiftSchwartzNPoint (d := d) t g.f))) =
      ∫ r : ℝ, 𝓕 (section43PsiZTimeTest t ht) r *
        R.W (n + (m+1)) (φ.conjTensorProduct (timeShiftSchwartzNPoint (d := d) r ψ)) := by
  obtain ⟨lgc⟩ := growth_exists h.growth
  obtain ⟨initial⟩ := OSIIChapterV.InitialGeneratedLogarithmicStageLevelData.exists_initial_ofOS
    (toOS E)
  have hp : IsWickRotationPair (toOS E).schwinger R.W := (pair_iff E.S R.W).mp h.pair
  have he := initial.strictGeneratedFullFrequency_sourcePairing_pos lgc n m φ ψ
    ⟨f.f,f.ordered⟩ ⟨g.f,g.ordered⟩ f.compact g.compact hf.representative hg.representative ht
  rw [← he, flat_time_packet φ ψ ht _ (initial.strictGeneratedFullFrequency_support lgc (n+m)),
    wickRotationPair_unique hp (initial.strictGenerated_isWickRotationPair lgc)]
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  dsimp only
  apply congrArg (_ * ·)
  exact initial.strictGeneratedFullFrequency_physicsFourier lgc (n+m)
    (φ.conjTensorProduct (timeShiftSchwartzNPoint (d := d) r ψ))

end UniqueCFT.GNS.Spectrum.Wick
end
