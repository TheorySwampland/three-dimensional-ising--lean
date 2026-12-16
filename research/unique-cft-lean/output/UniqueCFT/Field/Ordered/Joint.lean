module

public import UniqueCFT.Field.Ordered.Definition
public import NonzeroQFT.RegularityOrder
import NonzeroQFT.ContactMeasure
import QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.Definition
import IsingI.Contact
import IsingI.Moments
import IsingI.Universal

/-! The positive joint moment measure on all configurations.
The collision estimate for the selection probe gives absolute
continuity, and changing the field unit multiplies the pairing by
one scalar at each degree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.OrderedTest

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (inverseScale selectionProbe ProbeMomentsConverge
    hasFreeBoxWickBound criticalBeta_nonneg exists_ultrafilter_cutoffJointConvergence
    CutoffJointConvergenceAlong isMagnetizationAtMesh DistinctAxisProjections
    ae_distinctAxisProjections)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {n : ℕ}

def tensor (f : Fin n → RealTest) (x : Config 2 n) : ℂ := ↑(∏ i, f i (x i))

theorem tensor_compact (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport (⇑(f i))) :
    HasCompactSupport (tensor f) := by
  let K := Set.univ.pi (fun i => tsupport (⇑(f i)))
  have hK : IsCompact K := isCompact_univ_pi hf
  refine HasCompactSupport.intro' hK hK.isClosed ?_
  intro x hx
  by_contra h
  apply hx
  intro i _
  apply subset_tsupport
  exact fun hi => h (by rw [tensor, Finset.prod_eq_zero (Finset.mem_univ i) hi,
    Complex.ofReal_zero])

/-- A joint representation at a fixed degree in the original field units. -/
structure Joint (μ : FieldLaw) (n : ℕ) where
  law : Measure (Config 2 n)
  regular : law.Regular
  generic : ∀ᵐ x ∂law, DistinctAxisProjections x
  factor : ℂ
  pair : ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport (⇑(f i))) →
    Integrable (tensor f) law ∧ (mixedMoment μ f : ℂ) = factor * ∫ x, tensor f x ∂law

theorem exists_joint (hμ : IsSubsequentialScalingLimit ν p a μ) (n : ℕ) :
    Nonempty (Joint μ n) := by
  obtain ⟨η, c, _, ht, he⟩ := IsingI.normalized_to_selection hμ
  obtain ⟨N, hN, hp, hη⟩ := IsingI.selection_real_to_inverse ht
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) η :=
    (IsingI.mixed_moments_converge ν IsingI.selectionTest _ η hη).1
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence hη.1.1 hw
  let : l.NeBot := hl
  have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l := hc
  have hrep := hconv.representsFieldMoments hle
    (Eventually.of_forall fun j => isMagnetizationAtMesh (hη.1.1 j)) hm
  obtain ⟨ρ, hρ, _, hden⟩ := hconv.exists_jointMeasure_withDensity hle hη.1
    (IsingI.noDiagonalMass_of_selection hN hp hle hconv) n
  have hac : ρ ≪ volume := hden ▸ withDensity_absolutelyContinuous _ _
  refine ⟨ρ, hρ.1, hac.ae_le (ae_distinctAxisProjections n), (c ^ n : ℝ), ?_⟩
  intro f hf
  obtain ⟨_, g, hg, hi⟩ := hrep n f
  have hge : (g : Config 2 n → ℂ) = tensor f := funext hg
  obtain ⟨hint, heq⟩ := hρ.2 g (hge.symm ▸ tensor_compact f hf)
  rw [hge] at hint heq
  refine ⟨hint, ?_⟩
  rw [he, mixedMoment_rescale, Complex.ofReal_mul, ← heq, hi]
  rfl

end UniqueCFT.OrderedTest
end
