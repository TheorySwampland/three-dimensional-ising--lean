module

public import StressTensor.IsingIII.RadialSpin.Odd.Density.Integral
public import StressTensor.IsingIII.RadialSpin.Odd.Density.Test
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Density for exterior pairings on arbitrary open sets. The small
radius in the hypothesis may depend on the whole configuration.
Compact support and radius exchange supply a common integration radius. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Density

open Filter MeasureTheory Metric UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Shear.Element (point)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {u : Space μ} {F : Ambient μ} {U : Set (Point 2)}

private theorem exterior_small {n : ℕ} {f : Fin n → RealTest} (hU : IsOpen U)
    (hF : F ∈ localSpace μ Uᶜ) (hc : ∀ i, HasCompactSupport ⇑(f i))
    (hf : ∀ i, tsupport ⇑(f i) ⊆ U) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ i, ∀ z ∈ tsupport ⇑(f i), F ∈ localSpace μ (outsideAt z ρ) := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨δ, hδ, hd⟩ := (hc i).isCompact.exists_cthickening_subset_open hU (hf i)
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [ht.eventually_le_const hδ] with ρ hρ z hz
  refine localSpace_mono μ ?_ hF
  intro w hw
  change ρ < radius (w-z)
  by_contra! he
  apply hw
  apply hd
  apply closedBall_subset_cthickening hz δ
  rw [mem_closedBall, dist_eq_norm]
  exact (UniqueCFT.norm_le_euclidean_radius _).trans (he.trans hρ)

/-- Testing an exterior L² record against magnetic points at all sufficiently
small radii detects its full projection on the local space of the open set. -/
theorem orthogonal (hu : Mode hcf.1 Δ u) (hb : Color.Reads (point hμ hcf.1 u))
    (hU : IsOpen U) (hF : F ∈ localSpace μ Uᶜ)
    (hz : ∀ (n : ℕ) (y : Config 2 n), Function.Injective y → (∀ i, y i ∈ U) →
      ∀ᶠ s : ℝ in 𝓝[>] 0, (∫ ω, F ω * ∏ i, point hμ hcf.1 u (y i) s ω ∂μ.toMeasure) = 0) :
    ∀ G ∈ localSpace μ U, ⟪F, G⟫ = 0 := by
  apply of_tests hμ hU
  intro n f hc hf hd
  have hp : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ, hρ, hs, hl⟩ := (hp.and
    ((Color.spaced_small hc hd).and (exterior_small hU hF hc hf))).exists
  rw [integral_eq hμ hcf.1 hu hb hρ hc hs hl]
  apply integral_eq_zero_of_ae
  refine .of_forall fun y => ?_
  dsimp only [Pi.zero_apply]
  by_cases hw : (∏ i, f i (y i)) = 0
  · rw [hw, zero_mul]
  have hy (i) : y i ∈ tsupport ⇑(f i) :=
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp hw i (Finset.mem_univ i))
  have hi : Function.Injective y := by
    intro i j he
    by_contra hij
    exact Set.disjoint_left.mp (hd i j hij) (hy i) (he.symm ▸ hy j)
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨s, hsp, hsr, hzero⟩ := (hp.and ((ht.eventually_le_const hρ).and
    (hz n y hi fun i => hf i (hy i)))).exists
  have he := exchange hμ hcf hu hsp (show s ≤ ρ from hsr) (y := y)
    (fun i j hij => hs i j hij _ (hy i) _ (hy j)) (fun i => hl i _ (hy i))
  rw [← he, hzero, mul_zero]

private theorem continuous_radius : Continuous (radius : Point 2 → ℝ) := by
  unfold radius
  fun_prop

theorem orthogonal_inside (hu : Mode hcf.1 Δ u) (hb : Color.Reads (point hμ hcf.1 u))
    (hF : F ∈ localSpace μ (outside r))
    (hz : ∀ (n : ℕ) (y : Config 2 n), Function.Injective y → (∀ i, y i ∈ inside r) →
      ∀ᶠ s : ℝ in 𝓝[>] 0, (∫ ω, F ω * ∏ i, point hμ hcf.1 u (y i) s ω ∂μ.toMeasure) = 0) :
    ∀ G ∈ localSpace μ (inside r), ⟪F, G⟫ = 0 :=
  orthogonal hμ hcf hu hb (isOpen_lt continuous_radius continuous_const)
    (localSpace_mono μ (show outside r ⊆ (inside r)ᶜ from fun x hx => (show r < radius x from hx).not_gt) hF) hz

theorem orthogonal_outside (hu : Mode hcf.1 Δ u) (hb : Color.Reads (point hμ hcf.1 u))
    (hF : F ∈ localSpace μ (inside r))
    (hz : ∀ (n : ℕ) (y : Config 2 n), Function.Injective y → (∀ i, y i ∈ outside r) →
      ∀ᶠ s : ℝ in 𝓝[>] 0, (∫ ω, F ω * ∏ i, point hμ hcf.1 u (y i) s ω ∂μ.toMeasure) = 0) :
    ∀ G ∈ localSpace μ (outside r), ⟪F, G⟫ = 0 :=
  orthogonal hμ hcf hu hb (isOpen_lt continuous_const continuous_radius)
    (localSpace_mono μ (show inside r ⊆ (outside r)ᶜ from fun x hx => (show radius x < r from hx).not_gt) hF) hz

/-- A continuous functional supported on the exterior can be tested by
the same point products, with no separate bound on its Riesz vector. -/
theorem of_functional (hu : Mode hcf.1 Δ u) (hb : Color.Reads (point hμ hcf.1 u))
    (hU : IsOpen U) (A : Ambient μ →L[ℝ] ℝ)
    (hlocal : ∀ X : Ambient μ, (∀ F ∈ localSpace μ Uᶜ, ⟪F, X⟫ = 0) → A X = 0)
    (hz : ∀ (n : ℕ) (y : Config 2 n), Function.Injective y → (∀ i, y i ∈ U) →
      ∀ᶠ s : ℝ in 𝓝[>] 0, A (magneticProduct hμ hcf.1 u hu y s) = 0) :
    ∀ G ∈ localSpace μ U, A G = 0 := by
  let P := KernelScale.space μ Uᶜ
  let R := (InnerProductSpace.toDual ℝ (Ambient μ)).symm A
  have he (X : Ambient μ) : ⟪P.starProjection R, X⟫ = A X := by
    rw [Submodule.inner_starProjection_left_eq_right,
      show ⟪R, P.starProjection X⟫ = A (P.starProjection X) from InnerProductSpace.toDual_symm_apply]
    have hx := hlocal (X - P.starProjection X) (fun Y hY =>
      (real_inner_comm _ _).trans (Submodule.starProjection_inner_eq_zero X Y (show Y ∈ P from hY)))
    rw [map_sub] at hx
    exact (sub_eq_zero.mp hx).symm
  intro G hG
  rw [← he]
  apply orthogonal hμ hcf hu hb hU (P.starProjection_apply_mem R) _ G hG
  intro n y hi hy
  filter_upwards [hz n y hi hy] with s hs
  rw [← inner_magneticProduct hμ hcf.1 hu, he, hs]

end StressTensor.IsingIII.RadialSpin.Odd.Density
