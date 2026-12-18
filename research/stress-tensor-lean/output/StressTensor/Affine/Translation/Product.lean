module

public import StressTensor.Affine.Translation.Weight

/-! Signed exterior tests in the original infinite spin state and
arbitrary measurable functions of the low part of the actual report. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Entropy (readPattern)

variable {D : Finset Site} {ι : Type} [DecidableEq ι] {π : ↥D → ι}
    {ν : CriticalState} {b : Site → ℝ} {S : Finset ↥D} {V : Site → Point 2} {C : ℝ}
    {f : Space D → ℝ} {G : SpinConfiguration → ℝ}

def lowReading (π : ↥D → ι) (b : Site → ℝ) (S : Finset ↥D)
    (f : Space D → ℝ) (x : Sample D) := f (block π (observation b S x))

theorem lowReading_measurable (ν : CriticalState) (hm : Measurable f) :
    Measurable (lowReading π b S f) :=
  hm.comp ((block π).continuous_of_finiteDimensional.measurable.comp
    (observation_preserving ν b S).measurable)

theorem lowReading_reads (π : ↥D → ι) (b : Site → ℝ) (S : Finset ↥D) (f : Space D → ℝ) :
    ReadsLow π S (lowReading π b S f) := by
  intro i w z
  have he (u : Space D) : observation b S (i, switchPair S (u,z)) = u + masked D b S i := by
    rw [observation, select_shift]
    simp only [switchPair, select_twice, masked]
  simp only [lowReading, he, map_add, block_idem]

def spinPair (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D)
    (V : Site → Point 2) (π : ↥D → ι) (f : Space D → ℝ) (σ : SpinConfiguration) :=
  ∫ w, score ν D b V 0 (report D b S σ w) * f (block π (report D b S σ w))
    ∂Ward.noise D

theorem spinPair_local (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D)
    (V : Site → Point 2) (π : ↥D → ι) (f : Space D → ℝ) :
    SpinLocal D (spinPair ν b S V π f) := by
  intro σ τ h
  simp only [spinPair, report, signal_reads D b σ τ h]

theorem weight_identity (V : Site → Point 2) (hg : Integrable G ν.val.toMeasure)
    (hf : MemLp (lowReading π b S f) 8 (law ν D)) :
    (∫ σ, G σ * spinPair ν b S V π f σ ∂ν.val.toMeasure) =
      ∫ x, sampleScore ν b S V x * (lowReading π b S f x *
        spinWeight D (conditional ν D G) x) ∂law ν D := by
  have hi : Integrable (fun x => sampleScore ν b S V x * (lowReading π b S f x *
      spinWeight D (conditional ν D G) x)) (law ν D) :=
    (sampleScore_l2 ν b S V).integrable_mul
      (show MemLp (lowReading π b S f * spinWeight D (conditional ν D G)) 2 (law ν D) from
        (product_four hf (spinWeight_lp ν D (conditional ν D G))).1.mono_exponent (by norm_num))
  rw [← conditional_pair hg (spinPair_local _ _ _ _ _ _), Ward.law_integral ν D hi]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [sampleScore, lowReading, observation, signal_read,
    spinWeight_read (conditional_local ν D G), ← mul_assoc, integral_mul_const, spinPair, report]
  exact mul_comm _ _

theorem Fourth.weight (h : Fourth ν b S V π C) (hc : 0 ≤ C)
    (hm : Measurable f) (hf : MemLp (lowReading π b S f) 8 (law ν D))
    (hg : Integrable G ν.val.toMeasure) :
    |∫ σ, G σ * spinPair ν b S V π f σ ∂ν.val.toMeasure| ≤
      C * lpNorm (lowReading π b S f) 8 (law ν D) *
        lpNorm (conditional ν D (fun σ => |G σ|)) 8 ν.val.toMeasure := by
  rw [weight_identity V hg hf]
  refine (h.product hc (lowReading_reads _ _ _ _) (fun _ _ _ => rfl)
    (lowReading_measurable ν hm) (spinWeight_measurable _ _) hf
      (spinWeight_lp ν D (conditional ν D G))).trans ?_
  exact mul_le_mul_of_nonneg_left (spinWeight_conditional ν D G)
    (mul_nonneg hc lpNorm_nonneg)

end StressTensor.Affine.Translation
end

