module

public import UniqueCFT.Entropy.Transfer.WeakSample
public import UniqueCFT.Lattice.Sharp.Realization
public import UniqueCFT.Lattice.Sharp.Support
public import UniqueCFT.Field.Coupling.ShiftLp
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A single realization for every bounded continuous field test

Only the Hermite coordinates are used in choosing the subsequence.
All other bounded continuous tests then converge in L² on that coupling.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Coupling Entropy.Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (hermiteBasis)
open scoped Topology

theorem field_separable (μ : FieldLaw) : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ.toMeasure) := by
  have hc : MeasurableSpace.CountablyGenerated TemperedField := by
    have h := MeasurableSpace.CountablyGenerated.comap fieldCoordinate
    rwa [coordinate_comap] at h
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 μ.toMeasure) := inferInstance
  infer_instance

abbrev bulkMap (μ : FieldLaw) := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
  Prod.fst (limit_law μ)

structure Realization (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ) (μ : FieldLaw) where
  limit : IsSubsequentialScalingLimit ν p a μ
  spin : ℕ → Space → SpinConfiguration
  measure : ∀ n, MeasurePreserving (spin n) (law μ) ν.val.toMeasure
  coordinates : ∀ᵐ ω ∂law μ, Tendsto (fun n =>
    fieldCoordinate (normalizedMagnetization ν p (a n) (spin n ω))) atTop
      (𝓝 (fieldCoordinate ω.1))
  windows : ∀ V, Narrow.Germ.TileWindows ν p a spin (law μ)
    ((localField V).comap Prod.fst) V

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem exists_realization (hμ : IsSubsequentialScalingLimit ν p a μ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Nonempty (Realization ν p (a ∘ s) μ) := by
  obtain ⟨s, spin, hs, hspin, ht, hw⟩ := exists_tile_sample hμ hermiteBasis
  have hm : IsVanishingMesh (a ∘ s) := ⟨fun _ => hμ.1.1 _, hμ.1.2.comp hs.tendsto_atTop⟩
  exact ⟨s, hs, ⟨⟨⟨hm, hμ.2.comp hs.tendsto_atTop⟩, spin, hspin,
    ht.mono fun _ hω => tendsto_pi_nhds.mpr hω, hw⟩⟩⟩

namespace Realization

variable (r : Realization ν p a μ)

def comp {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : Realization ν p (a ∘ s) μ where
  limit := ⟨⟨fun _ => r.limit.1.1 _, r.limit.1.2.comp hs⟩, r.limit.2.comp hs⟩
  spin := r.spin ∘ s
  measure n := r.measure (s n)
  coordinates := r.coordinates.mono fun _ h => h.comp hs
  windows := by
    intro V h hh hq k hk
    obtain ⟨f, hf, ht⟩ := r.windows V h hh hq k hk
    exact ⟨f, hf, ht.mono fun _ hω => hω.comp hs⟩

def field (n : ℕ) (ω : Space) := normalizedMagnetization ν p (a n) (r.spin n ω)

theorem measurable_field (n : ℕ) : Measurable (r.field n) :=
  (normalized_measurable ν p (r.limit.1.1 n)).comp (r.measure n).measurable

theorem integral_limit (f : BoundedContinuousFunction TemperedField ℝ) :
    Tendsto (fun n => ∫ ω, f (r.field n ω) ∂law μ) atTop (𝓝 (∫ z, f z ∂μ.toMeasure)) := by
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp r.limit.2 f).congr fun n => ?_
  rw [Function.comp_apply, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map, integral_map (normalized_measurable ν p
    (r.limit.1.1 n)).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    ← (r.measure n).map_eq]
  exact integral_map (r.measure n).measurable.aemeasurable
    (f.continuous.measurable.comp (normalized_measurable ν p
      (r.limit.1.1 n))).aestronglyMeasurable

theorem sample_limit (f : BoundedContinuousFunction TemperedField ℝ)
    {v : Lp ℝ 2 μ.toMeasure} (hv : v =ᵐ[μ.toMeasure] ⇑f) :
    Tendsto (fun n => boundedSample (law μ) (r.measurable_field n) f) atTop (𝓝 (bulkMap μ v)) := by
  have h := tendsto_bounded_sample r.measurable_field (limit_law μ)
    continuous_fieldCoordinate coordinate_comap.ge r.coordinates r.integral_limit f
  rwa [boundedSample_eq (limit_law μ) f hv] at h

end Realization
end UniqueCFT.Transfer
end
