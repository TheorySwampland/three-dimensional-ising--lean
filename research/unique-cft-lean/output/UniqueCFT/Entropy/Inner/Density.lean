module

public import UniqueCFT.Entropy.Inner.Root
import Mathlib.Tactic.Linarith

/-! The cap history and the same history with the opposite wing added
are horizontal translates of histories of two different lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

variable {S : Finset Site → ℝ} {b r u v : ℝ} {z : ℂ}

theorem capTime_add (r u : ℝ) (z : ℂ) :
    capTime r ((u : ℂ) + z) = u + capTime r z := by
  simp only [capTime, Complex.add_re, Complex.add_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_add, add_sub_assoc]

theorem tube_union_left_wing (r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    tube r 0 v ∪ wing r (-u) 0 = tube r (-u) v := by
  have he : ball (0 : ℂ) r ⊆ tube r 0 v := by
    simpa only [tube_singleton, Complex.ofReal_zero] using tube_mono (le_refl (0 : ℝ)) hv r
  rw [← tube_union (neg_nonpos.mpr hu) le_rfl hv r, wing, union_comm]
  exact Set.ext fun x => by
    simp only [Set.mem_union, Set.mem_sdiff]
    specialize @he x
    tauto

theorem rooted_history_add (hu : 0 ≤ u) (hz : 0 ≤ capTime r z) (a : Circle) :
    sites (rootSample a z) (tube r 0 (capTime r z)) ∪
      sites (rootSample a z) (wing r (-u) 0) =
      sites (rootSample a ((u : ℂ) + z)) (tube r 0 (capTime r ((u : ℂ) + z))) := by
  rw [← sites_union (window_tube _ _ _).bounded (window_wing _ _ _).bounded,
    tube_union_left_wing _ hu hz]
  ext i
  rw [mem_sites (window_tube _ _ _).bounded, mem_sites (window_tube _ _ _).bounded,
    position_rootSample, position_rootSample, mem_tube, mem_tube, capTime_add]
  simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re, zero_add]
  exact and_congr_right fun _ => and_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith)

/-- Averaged conditional entropy of the spin at the point z just before entry. -/
def frontDensity (S : Finset Site → ℝ) (r : ℝ) (z : ℂ) :=
  ∫ a, increment S 0 (sites (rootSample a z) (tube r 0 (capTime r z))) ∂orientation

theorem measurable_frontDensity (S : Finset Site → ℝ) (r : ℝ) :
    Measurable (frontDensity S r) := by
  have h : Measurable (fun p : ℂ × Circle =>
      increment S 0 (sites (rootSample p.2 p.1) (tube r 0 (capTime r p.1)))) :=
    (measurable_of_countable (increment S 0)).comp (measurable_tube_sites
      (measurable_rootSample.comp (measurable_snd.prodMk measurable_fst)) measurable_const
      measurable_const ((continuous_capTime r).measurable.comp measurable_fst))
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem integrable_rooted_increment (hb : SiteBound S b) (r : ℝ) (z : ℂ) :
    Integrable (fun a => increment S 0
      (sites (rootSample a z) (tube r 0 (capTime r z)))) orientation :=
  Integrable.of_bound ((measurable_of_countable (increment S 0)).comp
    ((measurable_sites (window_tube _ _ _)).comp
      (measurable_rootSample.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
    b (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hb _ _)

theorem frontDensity_abs_le (hb : SiteBound S b) (r : ℝ) (z : ℂ) :
    |frontDensity S r z| ≤ b := by
  apply abs_integral_le_integral_abs.trans
  simpa using integral_mono (integrable_rooted_increment hb r z).abs (integrable_const b)
    (fun _ => hb _ _)

theorem integral_rootedGain (hb : SiteBound S b) (hu : 0 ≤ u)
    (hz : 0 ≤ capTime r z) :
    (∫ a, rootedGain S (wing r (-u) 0) r a z ∂orientation) =
      frontDensity S r z - frontDensity S r ((u : ℂ) + z) := by
  rw [frontDensity, frontDensity, ← integral_sub (integrable_rooted_increment hb _ _)
    (integrable_rooted_increment hb _ _)]
  simp only [rootedGain, siteGain_eq, rooted_history_add hu hz]

end UniqueCFT.Entropy.Sweep.Inner
end
