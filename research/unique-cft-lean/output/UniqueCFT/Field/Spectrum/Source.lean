module

public import UniqueCFT.Field.GNS.Wightman
public import OSReconstruction.Adapter.Euclidean
public import OSReconstruction.Adapter.Wightman
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVINativeReconstruction
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSIIOriginalGrowth

/-! The all-degree source pairing of OS II, in the conventions of the
given Wightman family. Wick uniqueness transports the coefficient formula
from the native construction to this very family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WickRotationReconstruction
open scoped InnerProductSpace

variable {d n m : ℕ} [NeZero d]

abbrev Euclidean (d : ℕ) [NeZero d] := OS d E2.InteriorPositiveTime E4.Schwartz

abbrev Source (d n : ℕ) [NeZero d] := Section43CompactOrderedSource d n

abbrev Hilbert (E : Euclidean d) := OSHilbertSpace (toOS E)

structure Pair (E : Euclidean d) (R : WightmanFamily d) : Prop where
  growth : OriginalGrowth E.S
  pair : IsWickPair E.S R.W

def source (E : Euclidean d) (f : Source d n) : Hilbert E :=
  osiiPositiveTimeSingleVectorCLM (toOS E) n ⟨f.f,f.ordered⟩

def Matches (f : Source d n) (φ : Test d n) : Prop :=
  section43FrequencyProjection d n φ = section43FourierLaplaceTransformComponentMap d n f

theorem matches_exists (f : Source d n) : ∃ φ, Matches f φ :=
  section43FrequencyProjection_surjective d n _

theorem matches_dense (d n : ℕ) [NeZero d] : Dense {φ : Test d n | ∃ f, Matches f φ} := by
  apply (dense_section43FourierLaplace_compact_ordered_frequency_preimage d n).mono
  rintro φ ⟨f,hf⟩
  exact ⟨f,hf.symm⟩

theorem source_inner (E : Euclidean d) (f : Source d n) (g : Source d m) :
    ⟪source E f,source E g⟫_ℂ =
      (toOS E).S (n+m) (ZeroDiagonalSchwartz.ofClassical (f.f.osConjTensorProduct g.f)) :=
  osiiPositiveTimeSingleVectorCLM_inner_eq_schwinger (toOS E) n m
    ⟨f.f,f.ordered⟩ ⟨g.f,g.ordered⟩

variable {E : Euclidean d} {R : WightmanFamily d}

theorem growth_exists (h : OriginalGrowth E.S) :
    Nonempty (OSLinearGrowthCondition d (toOS E)) := by
  obtain ⟨hn,s,a,γ,hs,ha,hb⟩ := h
  let G : OSIIOriginalLinearGrowthCondition d (toOS E) := by
    refine ⟨hn,s,hs,a,γ,ha,?_⟩
    intro k hk f
    rw [seminorm_eq]
    exact hb k hk f
  exact ⟨G.toArityLinearGrowthCondition⟩

theorem Pair.source_pairing (h : Pair E R) {f : Source d n} {g : Source d m}
    {φ : Test d n} {ψ : Test d m} (hf : Matches f φ) (hg : Matches g ψ) :
    ⟪source E f,source E g⟫_ℂ = R.W (n+m) (φ.conjTensorProduct ψ) := by
  obtain ⟨lgc⟩ := growth_exists h.growth
  obtain ⟨initial⟩ := OSIIChapterV.InitialGeneratedLogarithmicStageLevelData.exists_initial_ofOS
    (toOS E)
  have hp : IsWickRotationPair (toOS E).schwinger R.W := (pair_iff E.S R.W).mp h.pair
  rw [source_inner, wickRotationPair_unique hp (initial.strictGenerated_isWickRotationPair lgc)]
  exact (initial.strictGeneratedFullBoundary_sourcePairing lgc n m φ ψ
    ⟨f.f,f.ordered⟩ ⟨g.f,g.ordered⟩ f.compact g.compact hf hg).symm

end UniqueCFT.GNS.Spectrum.Wick
end
