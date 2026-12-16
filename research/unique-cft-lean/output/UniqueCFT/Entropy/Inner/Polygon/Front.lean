module

public import UniqueCFT.Entropy.Inner.Polygon.Elongation
import UniqueCFT.Geometry.Polygon.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite elongation gap pays for a selected circular arc of
the polygon. A common outward thickening and inward truncation remove
the dependence on the entrance displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

variable {S : Finset Site → ℝ} {M r s t l η δ u : ℝ} {A B : Set ℂ} {n : ℕ}

/-- Horizontal deficit at zero displacement, tested with finite
conditioning regions B and C. -/
def frontCost (S : Finset Site → ℝ) (r : ℝ) (B C : Set ℂ) (η : ℝ) :=
  ∫ θ in Ioo 0 η, r * sin θ *
    (rootCost S B (capPoint r 0 θ) - rootCost S C (capPoint r 0 θ))

private theorem translated_le (h : StripEntropy S M) (ho : IsOpen A)
    (hu : u ∈ Icc 0 s) (hs : s ≤ δ) (t : ℝ) (z : ℂ) :
    rootCost S (extend A (-δ) δ) z - rootCost S (extend A (-t) (-δ)) z ≤
      rootCost S (extend A 0 s) ((u:ℂ)+z) - rootCost S (extend A (-t) 0) ((u:ℂ)+z) := by
  rw [rootCost_translate, rootCost_translate]
  apply sub_le_sub
  · exact rootCost_antitone h.submod h.site (extend_open ho _ _).measurableSet
      (extend_open ho _ _).measurableSet
      (extend_mono (by linarith [hu.2]) (by linarith [hu.1]) _) _
  · exact rootCost_antitone h.submod h.site (extend_open ho _ _).measurableSet
      (extend_open ho _ _).measurableSet
      (extend_mono (by linarith [hu.1]) (by linarith [hu.2]) _) _

private def project (r : ℝ) (z : ℂ) := z - (capTime r z : ℂ)

private theorem project_capPoint (hr : 0 < r) (u : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    project r (capPoint r u θ) = capPoint r 0 θ := by
  rw [project,capTime_capPoint hr.le u (Ioo_subset_Icc_self hθ),
    sub_eq_iff_eq_add, add_comm, capPoint_add, zero_add]

private theorem integrable_cost (h : StripEntropy S M) (ha : Window A)
    (hb : Window B) {f : ℂ → ℂ} (hf : Measurable f) :
    IntegrableOn (fun z => rootCost S A (f z)) B := by
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr hb.bounded.measure_lt_top.ne
  refine Integrable.of_bound (measurable_rootCost S (K := fun _ => A)
    (measurable_snd ha.measurable) hf).aestronglyMeasurable M ?_
  exact .of_forall fun _ => by rw [Real.norm_eq_abs]; exact rootCost_bound h.site _ _

theorem gap_lower (h : StripEntropy S M) (hn : 2 ≤ n) (hl : 0 ≤ l)
    (hr : 0 < r) (hη : η ∈ Icc 0 (turn n)) (hs : 0 < s) (hd : s ≤ δ) (ht : 0 ≤ t) :
    let A := rounded n l r
    s * frontCost S r (extend A (-δ) δ) (extend A (-t) (-δ)) η ≤ extensionGap S A s t := by
  let K := rounded n l r
  let B := extend K (-δ) δ
  let C := extend K (-t) (-δ)
  let F := fun z => rootCost S B (project r z) - rootCost S C (project r z)
  have hw := window_rounded n l r
  have ho := open_rounded n l r
  have hb := window_extend hw ho (-δ) δ
  have hc := window_extend hw ho (-t) (-δ)
  have hp : Measurable (project r) :=
    measurable_id.sub (Complex.measurable_ofReal.comp (continuous_capTime r).measurable)
  have hf : Measurable F :=
    (measurable_rootCost S (K := fun _ => B) (measurable_snd hb.measurable) hp).sub
      (measurable_rootCost S (K := fun _ => C) (measurable_snd hc.measurable) hp)
  have hF (z : ℂ) : |F z| ≤ M + M :=
    (abs_sub _ _).trans (add_le_add (rootCost_bound h.site _ _) (rootCost_bound h.site _ _))
  have hη' : η ∈ Icc 0 π :=
    ⟨hη.1,hη.2.trans ((turn_half hn).2.trans (half_le_self pi_pos.le))⟩
  have he : (∫ z in capSection r s η, F z) = s * frontCost S r B C η := by
    rw [integral_section hr s hη' hf hF]
    have hu (x : ℝ) : (∫ θ in Ioo 0 η, r * sin θ * F (capPoint r x θ)) =
        frontCost S r B C η := by
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      simp only [F,project_capPoint hr x (show θ ∈ Ioo 0 π from ⟨hθ.1,hθ.2.trans_le hη'.2⟩)]
    simp_rw [hu]
    rw [setIntegral_const, volume_real_Ico, sub_zero, max_eq_left hs.le, smul_eq_mul]
  have hs' := window_section r s η
  have hg := extensionGap_lower h hw ho (convex_rounded n l r) hs.le ht hs'
    (section_subset hn hl hr hs.le hη)
  refine le_trans he.ge (le_trans ?_ hg)
  refine integral_mono_ae
    ((integrable_cost h hb hs' hp).sub (integrable_cost h hc hs' hp))
    ((integrable_cost h (window_extend hw ho _ _) hs' measurable_id).sub
      (integrable_cost h (window_extend hw ho _ _) hs' measurable_id)) ?_
  filter_upwards [ae_restrict_mem hs'.measurable] with z hz
  have hu := (mem_right_wing.mp hz.1).2
  have hh := translated_le h ho (show capTime r z ∈ Icc 0 s from ⟨hu.1,hu.2.le⟩)
    hd t (project r z)
  rw [show (capTime r z:ℂ) + project r z = z from add_sub_cancel _ _] at hh
  exact hh

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
