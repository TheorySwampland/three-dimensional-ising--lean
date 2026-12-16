module

public import UniqueCFT.Conformal.Kelvin.Test
public import UniqueCFT.Entropy.FiniteChain.FieldLaw
public import UniqueCFT.Field.PlaneRemovalCylinder
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! A field is recovered almost surely from its test integrals away
from the inversion center. The reconstruction first approximates
compact tests in mean square, then uses the Schwartz topology to
recover each of the countably many Hermite coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Kelvin

open MeasureTheory Filter Set QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (hermiteBasis)
open scoped Topology

abbrev Probe := {f : RealTest // Good f}

def read (ω : TemperedField) (i : Probe) : ℝ := ω i.val

theorem measurable_read : Measurable read :=
  Measurable.of_eval fun _ => (continuous_eval_const _).measurable

theorem observation_embedding : MeasurableEmbedding fieldObservations := by
  refine ⟨fieldObservations_injective,fieldObservations_continuous.measurable,?_⟩
  intro S hS
  obtain ⟨U,hU,rfl⟩ := fieldObservations_comap.le _ hS
  rw [image_preimage_eq_inter_range,← image_univ]
  exact hU.inter (fieldObservations_measurable_closed isClosed_univ)

theorem measurable_eq : MeasurableEq TemperedField := by
  constructor
  have h := measurableSet_eq_fun
    (fieldObservations_continuous.measurable.comp measurable_fst)
    (fieldObservations_continuous.measurable.comp measurable_snd)
  simpa only [Function.comp_apply,fieldObservations_injective.eq_iff,diagonal] using h

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem decode_compact (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ g : (Probe → ℝ) → ℝ, Measurable g ∧ ∀ᵐ ω ∂μ.toMeasure, g (read ω) = ω f := by
  obtain ⟨u,hu,hl⟩ := exists_plane_removal_ae hμ f hf
  let i (n : ℕ) : Probe :=
    ⟨u n,(hu n).1,fun h => (hu n).2.2 0 h rfl⟩
  let G (n : ℕ) (x : Probe → ℝ) := x (i n)
  have hm (n : ℕ) : StronglyMeasurable (G n) := (measurable_pi_apply _).stronglyMeasurable
  exact ⟨fun x => limUnder atTop (G · x), (StronglyMeasurable.limUnder hm).measurable,
    hl.mono fun _ h => h.limUnder_eq⟩

theorem decode_test (hμ : IsSubsequentialScalingLimit ν p a μ) (f : RealTest) :
    ∃ g : (Probe → ℝ) → ℝ, Measurable g ∧ ∀ᵐ ω ∂μ.toMeasure, g (read ω) = ω f := by
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (SchwartzMap.dense_hasCompactSupport f)
  choose g hg he using fun n => decode_compact hμ _ (hu n)
  refine ⟨fun x => limUnder atTop (g · x),
    (StronglyMeasurable.limUnder (fun n => (hg n).stronglyMeasurable)).measurable,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hω
  exact (((ω.continuous.tendsto _).comp hl).congr fun n => (hω n).symm).limUnder_eq

theorem decoder (hμ : IsSubsequentialScalingLimit ν p a μ) :
    ∃ d : (Probe → ℝ) → TemperedField, Measurable d ∧ ∀ᵐ ω ∂μ.toMeasure, d (read ω) = ω := by
  choose g hg he using fun n => decode_test hμ (hermiteBasis n)
  let G (x : Probe → ℝ) (n : ℕ) := g n x
  have hm : Measurable G := Measurable.of_eval hg
  refine ⟨observation_embedding.invFun ∘ G,observation_embedding.measurable_invFun.comp hm,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hω
  have hx : G (read ω) = fieldObservations ω := funext hω
  rw [Function.comp_apply,hx]
  exact observation_embedding.leftInverse_invFun _

end UniqueCFT.Kelvin
end
