module

public import UniqueCFT.Model.OrbitLaw
public import UniqueCFT.Field.CharacteristicCosine
public import UniqueCFT.Limit.Equivalence
import IsingI.Moments

/-! Scalar criteria for convergence of the variance-normalized trajectory.
The cluster values of a transferable observable form a compact interval.
Compactly supported nonnegative windows suffice for the moment and cosine
criteria. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Topology MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Selection

variable {ν : CriticalState} {p : NormalizationTest}

/-- No additional cluster values appear on passing from tangent laws
to a scalar observable on the cutoff family. -/
theorem mesh_cluster_values_eq_image {E : Type*} [MetricSpace E]
    {g : ℝ → E} {f : FieldLaw → E}
    (hf : ∀ {a : ℕ → ℝ} {η : FieldLaw}, IsSubsequentialScalingLimit ν p a η →
      Tendsto (g ∘ a) atTop (𝓝 (f η))) :
    {x | MapClusterPt x (𝓝[>] 0) g} = f '' magneticLimitSet ν p := by
  ext x
  change MapClusterPt x (𝓝[>] 0) g ↔ _
  constructor
  · intro h
    obtain ⟨a, hx, ha⟩ := h.exists_seq_tendsto
    obtain ⟨k, η, hk, ht⟩ := exists_subsequence_of_tendsto_mesh ν p a ha
    exact ⟨η, ⟨a ∘ k, ht⟩, tendsto_nhds_unique (hf ht) (hx.comp hk.tendsto_atTop)⟩
  · rintro ⟨η, ⟨a, ht⟩, rfl⟩
    have ha : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht.1.2, Eventually.of_forall ht.1.1⟩
    exact MapClusterPt.of_comp ha (hf ht).mapClusterPt

/-- A real observable with limits controlled by the tangent law has a
nonempty compact connected set of cluster values on the full mesh. -/
theorem mesh_cluster_values_compact_connected {g : ℝ → ℝ} {f : FieldLaw → ℝ}
    (hf : ∀ {a : ℕ → ℝ} {η : FieldLaw}, IsSubsequentialScalingLimit ν p a η →
      Tendsto (g ∘ a) atTop (𝓝 (f η))) :
    IsCompact {x | MapClusterPt x (𝓝[>] 0) g} ∧ IsConnected {x | MapClusterPt x (𝓝[>] 0) g} := by
  rw [mesh_cluster_values_eq_image hf]
  have hc := continuousOn_magneticLimitSet_of_mesh hf
  exact ⟨(magneticLimitSet_compact ν p).image_of_continuousOn hc,
    (magneticLimitSet_connected ν p).image f hc⟩

/-- Every mixed moment is continuous on the actual tangent set, although
the product observable on individual tempered fields is unbounded. -/
theorem continuousOn_mixedMoment_magneticLimitSet (ν : CriticalState) (p : NormalizationTest)
    {n : ℕ} (f : Fin n → RealTest) :
    ContinuousOn (fun μ => mixedMoment μ f) (magneticLimitSet ν p) :=
  continuousOn_magneticLimitSet_of_mesh (g := fun t => mixedMoment (normalizedFieldLaw ν p t) f)
    (fun {a μ} h => ((IsingI.mixed_moments_converge ν p a μ h).1 n f).2.2)

/-- If the limit law is unique then each scalar observation of that law
has a singleton range, hence a range of empty interior. -/
private theorem interior_empty_of_unique (h : UniqueVarianceLimit ν p) (f : FieldLaw → ℝ) :
    interior (f '' magneticLimitSet ν p) = ∅ := by
  have hsub : (magneticLimitSet ν p).Subsingleton := by
    rintro μ ⟨a, hm⟩ η ⟨b, he⟩
    exact h a b μ η hm he
  exact interior_eq_empty_iff_dense_compl.mpr ((hsub.countable.image f).dense_compl ℝ)

/-- The field law is unique exactly when the range of each positive-window
even moment on the tangent set contains no open interval. -/
theorem unique_variance_iff_even_moment_ranges (ν : CriticalState) (p : NormalizationTest) :
    UniqueVarianceLimit ν p ↔
      ∀ f : RealTest, HasCompactSupport (⇑f) → (∀ x, 0 ≤ f x) → ∀ n : ℕ,
        interior ((fun μ => mixedMoment μ (fun _ : Fin (2 * n) => f)) ''
          magneticLimitSet ν p) = ∅ := by
  refine ⟨fun hu _ _ _ _ => interior_empty_of_unique hu _, ?_⟩
  intro h a b μ η hm he
  apply law_eq_of_nonneg_compact_even_moments (ν := ν) hm he
  intro f hf hp n
  have hval := eq_of_empty_interior (magneticLimitSet_connected ν p).isPreconnected
    (continuousOn_mixedMoment_magneticLimitSet ν p (fun _ : Fin (2 * n) => f))
    (h f hf hp n) (x := μ) (y := η) ⟨a, hm⟩ ⟨b, he⟩
  simpa only [mixedMoment, Fin.prod_const] using hval

/-- The even-moment criterion stated solely in terms of cutoff observations. -/
theorem unique_variance_iff_even_moment_clusters (ν : CriticalState) (p : NormalizationTest) :
    UniqueVarianceLimit ν p ↔
      ∀ f : RealTest, HasCompactSupport (⇑f) → (∀ x, 0 ≤ f x) → ∀ n : ℕ,
        interior {x | MapClusterPt x (𝓝[>] 0) (fun t =>
          mixedMoment (normalizedFieldLaw ν p t) (fun _ : Fin (2 * n) => f))} = ∅ := by
  rw [unique_variance_iff_even_moment_ranges]
  refine forall_congr' fun f => imp_congr_right fun _ => imp_congr_right fun _ =>
    forall_congr' fun n => ?_
  rw [mesh_cluster_values_eq_image (ν := ν) (p := p)
    (g := fun t => mixedMoment (normalizedFieldLaw ν p t) (fun _ : Fin (2 * n) => f))
    (f := fun μ => mixedMoment μ (fun _ : Fin (2 * n) => f))
    (fun {a μ} h => ((IsingI.mixed_moments_converge ν p a μ h).1 _ _).2.2)]

/-- The bounded cosine observables yield the same criterion, with no
moment hypotheses on the proposed sets of values. -/
theorem unique_variance_iff_cosine_ranges (ν : CriticalState) (p : NormalizationTest) :
    UniqueVarianceLimit ν p ↔
      ∀ f : RealTest, HasCompactSupport (⇑f) → (∀ x, 0 ≤ f x) →
        interior ((fun μ => fieldCosine μ f) '' magneticLimitSet ν p) = ∅ := by
  refine ⟨fun hu _ _ _ => interior_empty_of_unique hu _, ?_⟩
  intro h a b μ η hm he
  apply law_eq_of_nonneg_compact_cosine (ν := ν) hm he
  intro f hf hp
  exact eq_of_empty_interior (magneticLimitSet_connected ν p).isPreconnected
    (continuous_fieldCosine f).continuousOn (h f hf hp) ⟨a, hm⟩ ⟨b, he⟩

/-- The cosine criterion stated solely in terms of cutoff observations. -/
theorem unique_variance_iff_cosine_clusters (ν : CriticalState) (p : NormalizationTest) :
    UniqueVarianceLimit ν p ↔
      ∀ f : RealTest, HasCompactSupport (⇑f) → (∀ x, 0 ≤ f x) →
        interior {x | MapClusterPt x (𝓝[>] 0)
          (fun t => fieldCosine (normalizedFieldLaw ν p t) f)} = ∅ := by
  rw [unique_variance_iff_cosine_ranges]
  refine forall_congr' fun f => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [mesh_cluster_values_eq_image (ν := ν) (p := p)
    (g := fun t => fieldCosine (normalizedFieldLaw ν p t) f)
    (f := fun μ => fieldCosine μ f)
    (fun {_ μ} h => ((continuous_fieldCosine f).tendsto μ).comp h.2)]

end UniqueCFT
end
