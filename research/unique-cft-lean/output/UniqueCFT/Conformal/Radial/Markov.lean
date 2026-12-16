module

public import UniqueCFT.Conformal.Radial.ChartMirror
public import UniqueCFT.Conformal.Kelvin.Law
public import UniqueCFT.Conformal.Spectrum.Actual
import IsingI.Universal

/-! The spherical Markov property follows by conjugating the physical
time-plane separation. Both sides are transported before taking their
intersection in real L². Unit inversion acts identically on that
intersection by the time-reflection theorem on the plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Coupling Entropy.Kosaki GNS.Spectrum.Wick Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

private theorem transport_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q : Submodule ℝ E} [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (U : E →ₗᵢ[ℝ] E) (h₁ : ∀ x ∈ P, U x ∈ Q) (h₂ : ∀ y ∈ Q, ∃ x ∈ P, U x = y)
    (x : E) : U (P.starProjection x) = Q.starProjection (U x) := by
  refine (eq_starProjection_of_mem_of_inner_eq_zero (h₁ _ (P.starProjection_apply_mem x)) ?_).symm
  intro y hy
  obtain ⟨z,hz,rfl⟩ := h₂ _ hy
  rw [← map_sub,U.inner_map_map,starProjection_inner_eq_zero _ _ hz]

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {φ : TemperedField ≃ᵐ TemperedField}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (h : Kelvin.Reads μ Δ φ)

include hμ h in
theorem fixed {x : Ambient μ} (hx : x ∈ sphere μ) :
    Lp.compMeasurePreserving φ hm x = x := by
  obtain ⟨_,_,_,_,_,hR⟩ := IsingI.every_subsequential_limit_is_qft_normalized ν p a μ hμ
  apply (Chart.pull hμ hm).injective
  rw [Chart.mirror_lp hμ hm h]
  exact fixed_of_two_sides hμ (actualPair hR) (partner_spec hR)
    (Chart.pull_local hμ hm h Chart.inside_iff hx.1)
    (Chart.pull_local hμ hm h Chart.outside_iff hx.2)

include hμ h hm in
theorem Chart.projects (he : φ.symm = φ) (x : Ambient μ) :
    Chart.pull hμ hm ((sphere μ).starProjection x) =
      (lpMeas ℝ ℝ globalGerm 2 μ.toMeasure).starProjection (Chart.pull hμ hm x) := by
  refine transport_projection _ ?_ ?_ x
  · intro y hy
    have hs : GermSeparation (lpMeas ℝ ℝ globalGerm 2 μ.toMeasure)
        (localSpace μ positiveTime) (localSpace μ negativeTime) := separates hμ
    rw [← hs.inf (plane_below hμ) (plane_below_negative hμ)]
    exact ⟨Chart.pull_local hμ hm h Chart.inside_iff hy.1,
      Chart.pull_local hμ hm h Chart.outside_iff hy.2⟩
  intro y hy
  exact ⟨Chart.push hμ hm y,
    ⟨Chart.push_local hμ hm h he Chart.inside_iff (plane_below hμ hy),
      Chart.push_local hμ hm h he Chart.outside_iff (plane_below_negative hμ hy)⟩,
    Chart.pull_push hμ hm y⟩

include hμ in
theorem separation (hcf : IsConformalField μ Δ) :
    GermSeparation (sphere μ) (localSpace μ (inside 1)) (localSpace μ (outside 1)) := by
  obtain ⟨φ,he,hp,hr⟩ := Kelvin.sample hμ hcf
  have ht : Kelvin.Reads μ Δ φ := hr
  intro x hx y hy
  have hs := separates hμ _ (Chart.pull_local hμ hp ht Chart.inside_iff hx)
    _ (Chart.pull_local hμ hp ht Chart.outside_iff hy)
  rw [← Chart.projects hμ hp ht he,← Chart.projects hμ hp ht he,
    LinearIsometry.inner_map_map,LinearIsometry.inner_map_map] at hs
  exact hs

end UniqueCFT.Radial
end
