module

public import UniqueCFT.Model.Uniqueness
public import UniqueCFT.Model.AngularSelection
public import UniqueCFT.Model.Balance

/-!
# Consequences of lattice selection

After the physical deformation argument, the entropy estimates have
two distinct uses. One fixed tangent gives existence of a non-Gaussian
conformal theory. Controlling excursions gives the full unique limit.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Selection
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ} {c : LawProfile → ℝ}

/-- Dilation by two and three already detects conformal tangents. -/
theorem conformal_tangent_of_two_scales {a : ℕ → ℝ} (ht : IsSubsequentialScalingLimit ν p a μ)
    (h₂ : transportLaw p μ 2 (by norm_num) = μ)
    (h₃ : transportLaw p μ 3 (by norm_num) = μ) :
    IsSubsequentialQFTLimit ν μ ∧ ∃ (R : WightmanFamily 2) (Δ : ℝ),
      IsNonGaussianQuantumField μ R ∧ IsConformalField μ Δ ∧ 1/2 < Δ ∧ Δ < 3/4 := by
  obtain ⟨hq, R, hR⟩ := tangent_quantum_field (ν := ν) ht
  have hf := (fixed_iff_two_three (ν := ν) ht).mpr ⟨h₂, h₃⟩
  obtain ⟨Δ, hs⟩ := (fixed_iff_scale_covariant (ν := ν) ht).mp hf
  obtain ⟨_, hk⟩ := exists_kernel (ν := ν) ht
  exact ⟨hq, R, Δ, hR, conformal_field_of_scale_limit (ν := ν) ht hs,
    TwoPoint.strict_dimension_bounds ht hs hk⟩

theorem conformal_tangent_of_balance {α : ℝ} (hα : 0 < α)
    (hf : ∀ (t : ℕ → ℝ) (μ : FieldLaw) (y x : ℝ), BalancedTangent ν p α t μ y x →
      transportLaw p μ 2 (by norm_num) = μ ∧ transportLaw p μ 3 (by norm_num) = μ) :
    ∃ (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ), IsSubsequentialQFTLimit ν μ ∧
      IsNonGaussianQuantumField μ R ∧ IsConformalField μ Δ ∧ 1/2 < Δ ∧ Δ < 3/4 := by
  obtain ⟨t, μ, y, x, h⟩ := exists_balanced_tangent ν p hα
  obtain ⟨h₂, h₃⟩ := hf t μ y x h
  obtain ⟨hq, R, Δ, hR, hc⟩ := conformal_tangent_of_two_scales h.field h₂ h₃
  exact ⟨μ, R, Δ, hq, hR, hc⟩

theorem unique_cft_of_selected_limit {G : Set LawProfile}
    (h : ∃ μ : FieldLaw, IsFullScalingLimit ν p μ ∧ lawProfile μ ∈ G) :
    HasUniqueCFTLimit ν := by
  obtain ⟨_, hμ, _⟩ := h
  exact unique_cft_of_full hμ

theorem unique_cft_of_potential
    (hc : PotentialControl M T L e)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hf : FixedOn p (equalitySet (magneticOrbit ν p) M T))
    (hl : LocalRigidity (magneticOrbit ν p) (equalitySet (magneticOrbit ν p) M T))
    (hv : EndpointValue (magneticOrbit ν p) M T L c) :
    HasUniqueCFTLimit ν :=
  unique_cft_of_selected_limit (full_limit_of_potential hc hb hf hl hv)

theorem unique_cft_of_loops
    (hc : PotentialControl M T L e)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hf : FixedOn p (equalitySet (magneticOrbit ν p) M T))
    (hl : LocalRigidity (magneticOrbit ν p) (equalitySet (magneticOrbit ν p) M T))
    (hv : LoopComparison (magneticOrbit ν p) M T L) :
    HasUniqueCFTLimit ν :=
  unique_cft_of_selected_limit (full_limit_of_loops hc hb hf hl hv)

/-- Selection on the critical plane needs only the three dynamical inputs. -/
theorem AngularSelection.unique_cft (h : AngularSelection ν)
    {Ω : Type*} [MeasurableSpace Ω] (Q : AngularProbe h.P Ω)
    (hf : FixedOn p (h.equality p))
    (hl : LocalRigidity (magneticOrbit ν p) (h.equality p))
    (he : Q.Comparison (magneticOrbit ν p) h.T h.Z) :
    HasUniqueCFTLimit ν :=
  unique_cft_of_selected_limit (h.full Q hf hl he)

end UniqueCFT
end
