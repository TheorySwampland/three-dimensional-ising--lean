module

public import UniqueCFT.Entropy.Inner.Polygon.Contain
public import UniqueCFT.Entropy.Inner.Test

/-! An angularly integrated common-cap comparison. Both terms are
nonnegative; the second is paid only with the small factor σ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided

/-- The part of the edge deficit on the common circular arc. -/
def edgeCost (S : Finset Site → ℝ) (r : ℝ) (A : Set ℂ) (η : ℝ) :=
  ∫ θ in Ioo 0 η, edgeDensity S r A θ

/-- Cost paid by the excess conditioning on the common arc. -/
def seamCost (S : Finset Site → ℝ) (r l : ℝ) (A : Set ℂ) (η : ℝ) :=
  ∫ θ in Ioo 0 η, seamDensity S r l A θ

variable {S : Finset Site → ℝ} {M r l v θ σ η : ℝ} {A : Set ℂ}

theorem integrable_root_arc (hb : SiteBound S M) (ha : MeasurableSet A)
    (r η : ℝ) : IntegrableOn (fun θ => rootCost S A (capPoint r 0 θ)) (Ioo 0 η) := by
  have hm : Measurable (fun θ => rootCost S A (capPoint r 0 θ)) :=
    measurable_rootCost S (K := fun _ => A) (measurable_snd ha)
      (measurable_capPoint measurable_const measurable_const measurable_id)
  exact Integrable.of_bound hm.aestronglyMeasurable M
    (.of_forall fun θ => by rw [Real.norm_eq_abs]; exact rootCost_bound hb _ _)

theorem integrable_seam (hb : SiteBound S M) (ha : IsOpen A) (r l η : ℝ) :
    IntegrableOn (seamDensity S r l A) (Ioo 0 η) :=
  ((integrable_root_arc hb (window_tube _ _ _).measurable r η).sub
    (integrable_root_arc hb ha.measurableSet r η)).const_mul _

theorem integrable_edge (hb : SiteBound S M) (ha : IsOpen A) (r η : ℝ) :
    IntegrableOn (edgeDensity S r A) (Ioo 0 η) := by
  have hi := ((integrable_root_arc hb ha.measurableSet r η).sub
    (integrable_root_arc hb (isOpen_leftReach ha).measurableSet r η)).const_mul (r^2)
  have he : edgeDensity S r A = fun θ => sin θ * (r^2 *
      (rootCost S A (capPoint r 0 θ) - rootCost S (leftReach A) (capPoint r 0 θ))) := by
    funext θ
    unfold edgeDensity
    ring
  rw [he]
  exact hi.bdd_mul (c := 1) continuous_sin.measurable.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_sin_le_one x)

theorem integrable_profile_gap (hb : SiteBound S M) (hσ : σ ≤ π/2) (r v : ℝ) :
    IntegrableOn (fun θ => fullProfile S r θ - capProfile S r v θ) (Ioo 0 σ) := by
  have he := integrable_residual hb unitTest r v
  simp only [one_mul] at he
  exact he.mono_set (Ioo_subset_Ioo_right hσ)

theorem residual_le_cost (h : StripEntropy S M) (hr : 0 < r) (hl : 0 ≤ l)
    (hv : l ≤ v*r) (ha : IsOpen A) (ht : tube r (-l) 0 ⊆ A)
    (hσ : 0 ≤ σ) (hση : σ ≤ η) (hη : η ≤ π/2) :
    profileRemainder S r (tipWeight σ) v ≤
      2 * edgeCost S r A η + 2 * σ * seamCost S r l A η := by
  have hi := (integrable_edge h.site ha r η).const_mul 2
  have hj := (integrable_seam h.site ha r l η).const_mul (2*σ)
  have hsub : Ioo 0 σ ⊆ Ioo 0 η := Ioo_subset_Ioo_right hση
  have hp : Ioo 0 η ⊆ Ioo 0 π := Ioo_subset_Ioo_right (hη.trans (half_le_self pi_pos.le))
  rw [profileRemainder_tip (hση.trans hη), edgeCost, seamCost,
    ← integral_const_mul, ← integral_const_mul, ← integral_add' hi hj]
  refine le_trans ?_ (setIntegral_mono_set (hi.add hj) ?_ (.of_forall fun _ hx => hsub hx))
  · refine integral_mono_ae (integrable_profile_gap h.site (hση.trans hη) r v)
      ((hi.add hj).mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact residual_pointwise h hr hl hv ha ht (hp (hsub hθ)) hθ.2.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact add_nonneg (mul_nonneg zero_le_two (edgeDensity_nonneg h ha (hp hθ) r))
      (mul_nonneg (mul_nonneg zero_le_two hσ) (seamDensity_nonneg h ha ht θ))

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
