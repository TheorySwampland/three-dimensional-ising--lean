module

public import UniqueCFT.Entropy.Inner.Horizontal
public import UniqueCFT.Entropy.Inner.Relative
import Mathlib.Tactic.Linarith

/-! Rooted probe information and the horizontal first variation.
No upper/lower half-circle symmetry is used for a fixed probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real
variable {S : Finset Site → ℝ} {P Q : Set ℂ} {m : ℂ → ℝ} {b r s v θ : ℝ}

/-- Rooted conditional mutual information averaged over lattice
orientations, with the probe held fixed. -/
def probeDensity (S : Finset Site → ℝ) (P : Set ℂ) (r : ℝ) (z : ℂ) :=
  ∫ a, rootedGain S P r a z ∂orientation

theorem measurable_probeDensity (S : Finset Site → ℝ) (hP : Window P) (r : ℝ) :
    Measurable (probeDensity S P r) := by
  have h := (measurable_rootedGain S hP r).comp
    (show Measurable (fun p : ℂ × Circle => (p.2, p.1)) from measurable_swap)
  simp only [Function.comp_def, Function.uncurry] at h
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem integrable_rootedGain (hb : SiteBound S b) (hP : Window P) (r : ℝ) (z : ℂ) :
    Integrable (fun a => rootedGain S P r a z) orientation :=
  Integrable.of_bound ((measurable_rootedGain S hP r).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable (2*b)
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact siteGain_abs hb _ _ _)

theorem probeDensity_abs_le (hb : SiteBound S b) (hP : Window P) (r : ℝ) (z : ℂ) :
    |probeDensity S P r z| ≤ 2*b := by
  apply abs_integral_le_integral_abs.trans
  simpa using integral_mono (integrable_rootedGain hb hP r z).abs (integrable_const (2*b))
    (fun _ => siteGain_abs hb _ _ _)

theorem root_notMem {z : ℂ} (hP : Window P) (hz : z ∉ P) (a : Circle) :
    0 ∉ sites (rootSample a z) P := by
  rw [mem_sites hP.bounded, position_rootSample]
  simpa only [map_zero, zero_add] using hz

theorem probeDensity_nonneg (h : Submodular S) (hP : Window P) (r : ℝ) {z : ℂ}
    (hz : z ∉ P) : 0 ≤ probeDensity S P r z :=
  integral_nonneg fun a => siteGain_nonneg h (root_notMem hP hz a)

theorem probeDensity_mono (h : Submodular S) (hb : SiteBound S b) (hP : Window P)
    (hQ : Window Q) (hpq : P ⊆ Q) (r : ℝ) {z : ℂ} (hz : z ∉ Q) :
    probeDensity S P r z ≤ probeDensity S Q r z :=
  integral_mono (integrable_rootedGain hb hP r z) (integrable_rootedGain hb hQ r z)
    fun a => siteGain_le h (sites_mono hQ.bounded hpq _) (root_notMem hQ hz a)

/-- The angular form of the cap reading retains the original two-sided
probe and the exact normal speed. -/
theorem capReading_angle (hs : TranslationInvariant S) (hb : SiteBound S b)
    (hP : Window P) (hr : 0 < r) (v : ℝ) (hm : Measurable m) (hm' : ∀ z, |m z| ≤ 1) :
    (∫ ω, capReading S P r v m ω ∂law) =
      ∫ s in Ico 0 v, ∫ θ in Ioo 0 π, r * sin θ *
        (m (capPoint r s θ) * probeDensity S P r (capPoint r s θ)) := by
  rw [integral_capReading hs hb hP _ _ hm hm']
  refine integral_wing hr v (hm.mul (measurable_probeDensity S hP r)) (b := 2*b) ?_
  intro z
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hm' z)).trans (probeDensity_abs_le hb hP _ _)

/-- Horizontal first variation of the finite probe, integrated from
the disk to the final tube. -/
theorem probeInfo_horizontal (hs : TranslationInvariant S) (h₀ : S ∅ = 0)
    (hb : SiteBound S b) (hP : Window P) (hr : 0 < r) (hv : 0 ≤ v) :
    probeInfo S P r v - probeInfo S P r 0 =
      ∫ s in Ico 0 v, ∫ θ in Ioo 0 π, r * sin θ * probeDensity S P r (capPoint r s θ) := by
  rw [probeInfo_sub h₀ hP hv,
    capReading_angle hs hb hP hr v measurable_const (fun _ => le_of_eq (abs_one))]
  simp only [one_mul]

end UniqueCFT.Entropy.Sweep.Inner
end
