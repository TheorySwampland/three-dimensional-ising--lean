module

public import UniqueCFT.Entropy.Inner.Density
import Mathlib.Tactic.Linarith

/-! A scalar potential for the weighted contacts. Its finite difference
is exact before any passage to the scaling limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

variable {S : Finset Site → ℝ} {b r u v : ℝ} {m : ℂ → ℝ}

theorem image_wing_add (r : ℝ) (hu : 0 ≤ u) (v : ℝ) :
    (fun z => (u : ℂ) + z) '' wing r 0 v = wing r 0 (u+v) \ wing r 0 u := by
  ext z
  obtain ⟨x, rfl⟩ := (Equiv.addLeft (u : ℂ)).surjective z
  change (u : ℂ) + x ∈ _ ↔ (u : ℂ) + x ∈ _
  simp only [mem_image, add_right_inj, exists_eq_right]
  rw [Set.mem_sdiff,
    mem_right_wing, mem_right_wing, mem_right_wing, capTime_add,
    Complex.add_im, Complex.ofReal_im, zero_add]
  constructor
  · rintro ⟨hy, hx, hv⟩
    exact ⟨⟨hy, add_nonneg hu hx, add_lt_add_right hv _⟩, fun h => by linarith [h.2.2]⟩
  · rintro ⟨⟨hy, hx, hv⟩, hn⟩
    have hn' : ¬ u + capTime r x < u := fun h => hn ⟨hy,hx,h⟩
    exact ⟨hy, by linarith, by linarith⟩

/-- Weighted front increments integrated over one wing. -/
def capPotential (S : Finset Site → ℝ) (r : ℝ) (m : ℂ → ℝ) (v : ℝ) :=
  ∫ z in wing r 0 v, m z * frontDensity S r z

theorem integrableOn_frontDensity (hb : SiteBound S b) (r u v : ℝ)
    (hm : Measurable m) (hm' : ∀ z, |m z| ≤ 1) :
    IntegrableOn (fun z => m z * frontDensity S r ((u : ℂ) + z)) (wing r 0 v) := by
  have : IsFiniteMeasure (volume.restrict (wing r 0 v)) :=
    isFiniteMeasure_restrict.mpr (window_wing _ _ _).bounded.measure_lt_top.ne
  refine Integrable.of_bound (hm.mul ((measurable_frontDensity S r).comp
    (measurable_const.add measurable_id))).aestronglyMeasurable b ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hm' _)).trans (frontDensity_abs_le hb _ _)

theorem integrableOn_capPotential (hb : SiteBound S b) (r v : ℝ)
    (hm : Measurable m) (hm' : ∀ z, |m z| ≤ 1) :
    IntegrableOn (fun z => m z * frontDensity S r z) (wing r 0 v) := by
  simpa only [Complex.ofReal_zero, zero_add] using integrableOn_frontDensity hb r 0 v hm hm'

theorem integral_shift_frontDensity (hb : SiteBound S b) (r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : Measurable m) (hm' : ∀ z, |m z| ≤ 1)
    (ht : ∀ (s : ℝ) (z : ℂ), m ((s : ℂ) + z) = m z) :
    (∫ z in wing r 0 v, m z * frontDensity S r ((u : ℂ) + z)) =
      capPotential S r m (u+v) - capPotential S r m u := by
  have hs : wing r 0 u ⊆ wing r 0 (u+v) :=
    Set.sdiff_subset_sdiff_left (tube_mono le_rfl (le_add_of_nonneg_right hv) _)
  rw [capPotential, capPotential, ← setIntegral_sdiff (window_wing _ _ _).measurable
    (integrableOn_capPotential hb _ _ hm hm') hs, ← image_wing_add r hu v,
    (measurePreserving_add_left volume (u : ℂ)).setIntegral_image_emb
      (measurableEmbedding_addLeft _)]
  simp only [ht]

/-- The same second difference holds for every horizontal-translation
invariant mask, even one asymmetric about the axis. -/
theorem weightedContact_eq (hs : TranslationInvariant S) (hb : SiteBound S b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : Measurable m) (hm' : ∀ z, |m z| ≤ 1)
    (ht : ∀ (s : ℝ) (z : ℂ), m ((s : ℂ) + z) = m z) (r : ℝ) :
    weightedContact S r u v m =
      capPotential S r m u + capPotential S r m v - capPotential S r m (u+v) := by
  have he : capPotential S r m u + capPotential S r m v - capPotential S r m (u+v) =
      capPotential S r m v - (capPotential S r m (u+v) - capPotential S r m u) := by ring
  rw [weightedContact, integral_capReading hs hb (window_wing _ _ _) _ _ hm hm',
    he, ← integral_shift_frontDensity hb r hu hv hm hm' ht, capPotential,
    ← integral_sub (integrableOn_capPotential hb _ _ hm hm')
      (integrableOn_frontDensity hb _ _ _ hm hm')]
  apply setIntegral_congr_fun (window_wing _ _ _).measurable
  intro z hz
  dsimp only
  rw [integral_rootedGain hb hu (mem_right_wing.mp hz).2.1, mul_sub]

end UniqueCFT.Entropy.Sweep.Inner
end
