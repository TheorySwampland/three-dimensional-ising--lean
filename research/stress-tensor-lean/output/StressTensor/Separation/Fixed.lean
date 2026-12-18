module

public import StressTensor.Separation.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Building the two coefficient identities from a bounded pairing on
fixed disjoint spheres. The coefficient on the vacuum channel includes
the magnetic two-point normalization and the chosen physical scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ t b r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {m : Space μ}
    {g : Fin 4} {w : Point 2} {v u : ℂ}

theorem fixed_pairing (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    (ht : 0 < t) (hb : 4*t ≤ b) (hr : 0 < r) (hr' : r ≤ 1)
    (F : Space μ →L[ℝ] Space μ →L[ℝ] ℝ) (Z : ℂ → Space μ) (V : ℂ → ℂ → ℝ)
    (he : (t*r)^(2*Δ) * V ((r : ℂ)*u) v =
      F (S hcf.1 (-Real.log (4*(t*r)/b)) (Shear.Element.pair hμ hcf.1 m (act g (plane w u))))
        (Z v)) :
    power (2*Δ) r * (V ((r : ℂ)*u) v : ℂ) =
    (⟪S hcf.1 (-Real.log r) (Shear.Element.pair hμ hcf.1 m (planar u)),
      outerState F (rotationTransfer hμ hcf g w t b) Z Δ t v⟫ : ℂ) := by
  rw [outerState_apply,rotationTransfer_pair hμ hcf hm hi g w ht hb hr hr',← he,
    Real.mul_rpow ht.le hr.le,mul_assoc,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos ht _).ne',
    power,Complex.ofReal_mul]

theorem fixed_vacuum (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    (g : Fin 4) (w : Point 2) (t b : ℝ) (F : Space μ →L[ℝ] Space μ →L[ℝ] ℝ)
    (Z : ℂ → Space μ) (H : ℂ → ℝ)
    (he : F (vacuum μ) (Z v) = H v) (hu : annulus u) :
    (⟪component hcf.1 0 (Shear.Element.pair hμ hcf.1 m (planar u)),
      outerState F (rotationTransfer hμ hcf g w t b) Z Δ t v⟫ : ℂ) =
      power (-2*Δ) ‖u‖ * (normalization Δ (‖m‖^2) t * (H v : ℂ)) := by
  rw [magnetic_component hμ hcf hm hi hu, sphere_smul_left, outerState_apply,
    rotationTransfer_vacuum,he]
  simp only [normalization,power,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
  ring

theorem radius_small : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr'
  exact ⟨hr,(show r < 1 from hr').le⟩

theorem fixed_expansion (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    (g : Fin 4) (w : Point 2) (ht : 0 < t) (hb : 4*t ≤ b)
    (F : Space μ →L[ℝ] Space μ →L[ℝ] ℝ) {Z : ℂ → Space μ} (hz : AnalyticAt ℝ Z 0)
    (V : ℂ → ℂ → ℝ) (H : ℂ → ℝ)
    (hv : ∀ᶠ v in 𝓝 0, F (vacuum μ) (Z v) = H v)
    (he : ∀ᶠ v in 𝓝 0, ∀ u, annulus u → ∀ r : ℝ, 0 < r → r ≤ 1 →
      (t*r)^(2*Δ) * V ((r : ℂ)*u) v =
      F (S hcf.1 (-Real.log (4*(t*r)/b)) (Shear.Element.pair hμ hcf.1 m (act g (plane w u))))
        (Z v)) :
    Expansion Δ (levels hμ hcf) (fun u v => (V u v : ℂ))
      (fun v => normalization Δ (‖m‖^2) t * (H v : ℂ)) := by
  apply Polar.expansion hμ hcf (X := fun u => Shear.Element.pair hμ hcf.1 m (planar u))
    (Y := outerState F (rotationTransfer hμ hcf g w t b) Z Δ t)
  refine ⟨RadialAnalytic.pair_smooth hμ hcf hm,outerState_smooth hz _ _ _ _,?_,?_,?_,
    RadialAnalytic.pair_component hμ hcf hm hi⟩
  · filter_upwards [radius_small,real_radius.eventually (eventually_eventually_nhds.mpr he)]
      with r hr hr'
    filter_upwards [hr'] with v hv'
    exact fun u hu => fixed_pairing hμ hcf hm hi ht hb hr.1 hr.2 F Z V (hv' u hu _ hr.1 hr.2)
  · intro θ
    filter_upwards [radius_small,(ray_limit θ).eventually he] with r hr hr'
    exact fixed_pairing hμ hcf hm hi ht hb hr.1 hr.2 F Z V (hr' _ (annulus_wave θ) _ hr.1 hr.2)
  filter_upwards [hv] with v hv'
  exact fun _ hu => fixed_vacuum hμ hcf hm hi g w t b F Z H hv' hu

end StressTensor.Separation
end
