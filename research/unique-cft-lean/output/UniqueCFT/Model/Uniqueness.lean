module

public import UniqueCFT.Model.Reduction
public import UniqueCFT.Model.OrbitReading
public import UniqueCFT.Conformal.ObservationBoundPath
public import UniqueCFT.Limit.TwoMesh.Fixed

/-!
# The remaining lattice problem

A scale-covariant tangent already has the full conformal law. Hence a
nonzero full weak limit in any units suffices for the normalized unique
CFT. Equivalently, subsequential limits in one fixed variance unit must
agree. These criteria do not require pure-power asymptotics.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {Δ : ℝ}

/-- The same law and the same dimension appear in both covariance properties. -/
theorem conformal_field_of_scale_limit (h : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) : IsConformalField μ Δ := by
  obtain ⟨K, hK⟩ := exists_kernel (ν := ν) h
  exact ⟨hs, K, hK, conformal_of_scale_limit (ν := ν) h hs hK⟩

theorem unique_cft_of_full (h : IsFullScalingLimit ν p μ) : HasUniqueCFTLimit ν := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ha := h.isSubsequentialScalingLimit (a := a) ⟨hp, hz⟩
  obtain ⟨_, _, hs⟩ := scaling_limit_has_dimension ν p μ h
  exact unique_cft_of_full_conformal h (conformal_field_of_scale_limit (ν := ν) ha hs)

theorem UniqueVarianceLimit.unique_cft (h : UniqueVarianceLimit ν p) : HasUniqueCFTLimit ν := by
  obtain ⟨_, hl⟩ := h.exists_full
  exact unique_cft_of_full hl

theorem unique_cft_iff_unique_variance (ν : CriticalState) (p : NormalizationTest) :
    HasUniqueCFTLimit ν ↔ UniqueVarianceLimit ν p :=
  ⟨fun h => h.unique_variance p, UniqueVarianceLimit.unique_cft⟩

theorem unique_cft_iff_full (ν : CriticalState) (p : NormalizationTest) :
    HasUniqueCFTLimit ν ↔ ∃ μ : FieldLaw, IsFullScalingLimit ν p μ :=
  (unique_cft_iff_unique_variance ν p).trans (unique_variance_limit_iff_exists_full ν p)

/-- No moments, reconstruction or comparison of units are required as inputs. -/
theorem unique_cft_iff_nonzero_weak (ν : CriticalState) :
    HasUniqueCFTLimit ν ↔ ∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw),
      IsWeakFieldLimit ν (𝓝[>] 0) id z μ ∧ IsNonzeroLaw μ := by
  constructor
  · rintro ⟨z, μ, _, _, hl, hq, _, _⟩
    exact ⟨z, μ, hl.1, hq.nonzero⟩
  · rintro ⟨_, _, h, hn⟩
    obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
    exact unique_cft_of_full (full_scaling_limit_of_weak h hn p)

theorem unique_cft_iff_two_meshes (ν : CriticalState) (p : NormalizationTest) :
    HasUniqueCFTLimit ν ↔ TwoMeshLimit ν p 2 3 := by
  rw [unique_cft_iff_unique_variance ν p, unique_variance_limit_iff_unique_full_limit,
    two_meshes_iff_unique_full_limit]

theorem unique_cft_iff_cosine_clusters (ν : CriticalState) (p : NormalizationTest) :
    HasUniqueCFTLimit ν ↔
      ∀ f : RealTest, HasCompactSupport (⇑f) → (∀ x, 0 ≤ f x) →
        interior {x | MapClusterPt x (𝓝[>] 0)
          (fun t => fieldCosine (normalizedFieldLaw ν p t) f)} = ∅ :=
  (unique_cft_iff_unique_variance ν p).trans (unique_variance_iff_cosine_clusters ν p)

end UniqueCFT
end
