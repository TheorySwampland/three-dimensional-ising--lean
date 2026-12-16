module

public import UniqueCFT.Limit.Full
public import UniqueCFT.Limit.TestChange
import UniqueCFT.Limit.Classification.Ratio
import IsingI.Moments
import IsingI.LawUnique

/-! Equivalent formulations of uniqueness for a prescribed critical free state.
Relative compactness supplies existence in a variance unit. The change of
units on the original sequence then compares with all nonzero weak limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- All subsequential weak limits at the same variance probe agree in law. -/
def UniqueVarianceLimit (ν : CriticalState) (p : NormalizationTest) : Prop :=
  ∀ (a b : ℕ → ℝ) (μ η : FieldLaw), IsSubsequentialScalingLimit ν p a μ →
    IsSubsequentialScalingLimit ν p b η → μ = η

/-- Full convergence for some positive deterministic lattice units, with
uniqueness up to positive rescaling among nonzero weak limits in any units. -/
def UniqueFullLimit (ν : CriticalState) : Prop :=
  ∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw),
    IsFieldLimit ν (𝓝[>] 0) id z μ ∧ IsNonzeroLaw μ ∧
      ∀ η : FieldLaw, IsWeakSubsequentialLimit ν η → IsNonzeroLaw η → EqualUpToRescaling μ η

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

/-- Relative compactness removes the subsequence once any two limits agree. -/
theorem UniqueVarianceLimit.exists_full (hu : UniqueVarianceLimit ν p) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ :=
  exists_full_limit_of_compactness_of_unique ν p
    (IsingI.exists_weakly_convergent_subsequence ν p) hu

/-- A full variance-normalized limit identifies any weak subsequential limit
at the same probe, including one along a nonmonotone mesh. -/
theorem eq_of_full_scaling_limit {a : ℕ → ℝ} {η : FieldLaw}
    (hl : IsFullScalingLimit ν p μ) (hη : IsSubsequentialScalingLimit ν p a η) :
    η = μ :=
  IsingI.law_limit_unique hη.2 (hl.isSubsequentialScalingLimit hη.1).2

/-- For the critical magnetization, nonzero full weak convergence alone
already supplies all mixed moments and the comparison with arbitrary units. -/
theorem unique_full_limit_of_weak {z : ℝ → NormalizationFactor}
    (h : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ) : UniqueFullLimit ν := by
  refine ⟨z, μ, full_field_limit_of_weak h hn, hn, ?_⟩
  rintro η ⟨a, w, ha, hw⟩ hη
  obtain ⟨c, _, he⟩ := ratio_of_two_nonzero_limits ha (weak_limit_along_mesh h ha) hn hw hη
  exact ⟨c, he⟩

/-- The nonzero limit in general units can be fixed back to any desired probe. -/
theorem UniqueFullLimit.exists_full (h : UniqueFullLimit ν) (q : NormalizationTest) :
    ∃ η : FieldLaw, IsFullScalingLimit ν q η := by
  obtain ⟨z, μ, hl, hn, _⟩ := h
  exact ⟨_, full_scaling_limit_of_weak hl.1 hn q⟩

/-- At fixed variance normalization the compactness theorem equates
uniqueness of subsequential limits with convergence on the full mesh. -/
theorem unique_variance_limit_iff_exists_full (ν : CriticalState) (p : NormalizationTest) :
    UniqueVarianceLimit ν p ↔ ∃ μ : FieldLaw, IsFullScalingLimit ν p μ := by
  refine ⟨UniqueVarianceLimit.exists_full, ?_⟩
  rintro ⟨μ, hl⟩ a b η ρ hη hρ
  exact (eq_of_full_scaling_limit (ν := ν) hl hη).trans
    (eq_of_full_scaling_limit (ν := ν) hl hρ).symm

/-- Any one variance probe detects existence and uniqueness in arbitrary units. -/
theorem exists_full_iff_unique_full_limit (ν : CriticalState) (p : NormalizationTest) :
    (∃ μ : FieldLaw, IsFullScalingLimit ν p μ) ↔ UniqueFullLimit ν := by
  refine ⟨?_, fun h => h.exists_full p⟩
  rintro ⟨μ, hl⟩
  obtain ⟨z, hlim, hn⟩ := exists_rescaled_field_limit (ν := ν) hl one_pos
  exact unique_full_limit_of_weak hlim.1 hn

/-- The global statement is equivalent to subsequential uniqueness at one
prescribed variance normalization. -/
theorem unique_variance_limit_iff_unique_full_limit (ν : CriticalState) (p : NormalizationTest) :
    UniqueVarianceLimit ν p ↔ UniqueFullLimit ν :=
  (unique_variance_limit_iff_exists_full ν p).trans (exists_full_iff_unique_full_limit ν p)

/-- Once uniqueness holds for one probe, it holds for every probe. -/
theorem UniqueVarianceLimit.change_test (h : UniqueVarianceLimit ν p) (q : NormalizationTest) :
    UniqueVarianceLimit ν q :=
  (unique_variance_limit_iff_unique_full_limit ν q).mpr
    ((unique_variance_limit_iff_unique_full_limit ν p).mp h)

end UniqueCFT
end
