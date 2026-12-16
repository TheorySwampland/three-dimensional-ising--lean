module

public import UniqueCFT.Entropy.Inner.Weight
public import UniqueCFT.Entropy.SweepScore
public import UniqueCFT.Entropy.SweepMean

/-! Rooting an entering spin at its physical location turns a lattice
sum of conditional information into a planar integral. The probe stays
fixed in physical coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

variable {S : Finset Site → ℝ} {b : ℝ} {P : Set ℂ} {m : ℂ → ℝ}

/-- Sample with site zero placed at the specified point. -/
def rootSample (a : Circle) (z : ℂ) : Circle × ℂ := (a, (rotation a).symm z)

theorem position_rootSample (a : Circle) (z : ℂ) (i : Site) :
    position (rootSample a z) i = rotation a (embed i) + z := by
  simp only [position, rootSample, map_add, LinearIsometryEquiv.apply_symm_apply]

theorem measurable_rootSample : Measurable (Function.uncurry rootSample) := by
  have he (a : Circle) (z : ℂ) : (rotation a).symm z = (a : ℂ)⁻¹ * z := by
    apply (rotation a).injective
    rw [LinearIsometryEquiv.apply_symm_apply, rotation_apply]
    exact (mul_inv_cancel_left₀ (Circle.coe_ne_zero a) z).symm
  change Measurable (fun p : Circle × ℂ => (p.1, (rotation p.1).symm p.2))
  simp only [he]
  exact measurable_fst.prodMk ((Circle.measurable_coe.comp measurable_fst).inv.mul measurable_snd)

/-- Information increment at the point z of the moving right cap. -/
def rootedGain (S : Finset Site → ℝ) (P : Set ℂ) (r : ℝ) (a : Circle) (z : ℂ) : ℝ :=
  siteGain S (sites (rootSample a z) P)
    (sites (rootSample a z) (tube r 0 (capTime r z))) 0

theorem measurable_rootedGain (S : Finset Site → ℝ) (hP : Window P) (r : ℝ) :
    Measurable (Function.uncurry (rootedGain S P r)) :=
  measurable_siteGain S ((measurable_sites hP).comp measurable_rootSample)
    (measurable_tube_sites measurable_rootSample measurable_const measurable_const
      ((continuous_capTime r).measurable.comp measurable_snd)) 0

theorem rootedGain_position (hs : TranslationInvariant S) (hP : Window P) (r : ℝ)
    (ω : Circle × ℂ) (i : Site) :
    rootedGain S P r ω.1 (position ω i) =
      siteGain S (sites ω P) (capHistory r ω i) i := by
  have he : rootSample ω.1 (position ω i) = (ω.1, embed i + ω.2) := by
    simp only [rootSample, position, LinearIsometryEquiv.symm_apply_apply]
  rw [rootedGain, he, siteGain_eq, siteGain_eq, ← hs.increment_add i 0,
    ← hs.increment_add i 0 (_ ∪ _), Finset.image_union, zero_add,
    sites_add (window_tube _ _ _), sites_add hP]
  rfl

/-- Exact first variation in integrated planar coordinates. -/
theorem integral_capReading (hs : TranslationInvariant S) (hb : SiteBound S b)
    (hP : Window P) (r v : ℝ) (hm : Measurable m) (hm' : ∀ z, |m z| ≤ 1) :
    (∫ ω, capReading S P r v m ω ∂law) =
      ∫ z in wing r 0 v, m z * (∫ a, rootedGain S P r a z ∂orientation) := by
  let g (a : Circle) (z : ℂ) := m z * rootedGain S P r a z
  have hg : Measurable (Function.uncurry g) :=
    (hm.comp measurable_snd).mul (measurable_rootedGain S hP r)
  have hg' : ∀ a z, |g a z| ≤ 2*b := by
    intro a z
    unfold g
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hm' _)).trans (siteGain_abs hb _ _ _)
  have he : capReading S P r v m = scoreSum g (wing r 0 v) := by
    funext ω
    simp only [capReading, scoreSum, g, rootedGain_position hs hP]
  rw [he, integral_scoreSum hg hg' (window_wing _ _ _)]
  simp only [g, integral_const_mul]

end UniqueCFT.Entropy.Sweep.Inner
end
