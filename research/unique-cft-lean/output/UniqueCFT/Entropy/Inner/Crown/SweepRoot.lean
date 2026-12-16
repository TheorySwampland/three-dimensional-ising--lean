module

public import UniqueCFT.Entropy.Inner.Crown.SweepGain
import Mathlib.Tactic.Linarith

/-! At the marked root, the actual history is inside the stadium.
After adding the outer part, it contains the entire rounded polygon.
Both entropy increments may therefore be compared on the same lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Real MeasureTheory UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon
open UniqueCFT.Geometry.Polygon

variable {n : ℕ} {N b e r θ M : ℝ} {g : Layout} {z : ℂ} {S : Finset Site → ℝ}

private theorem root_shift (S : Finset Site → ℝ) (A : Set ℂ) (v z : ℂ) :
    rootCost S {w | w-v ∈ A} z = rootCost S A (z-v) := by
  unfold rootCost
  apply integral_congr_ae
  filter_upwards with a
  apply congrArg (TwoSided.lower S)
  ext i
  change z + rotation a (embed i) - v ∈ A ↔ z-v + rotation a (embed i) ∈ A
  rw [add_sub_right_comm]

private theorem rooted_integrable (hs : SiteBound S M) {A : Set ℂ} (ha : Window A) (z : ℂ) :
    Integrable (fun a => increment S 0 (sites (rootSample a z) A)) orientation := by
  have hm : Measurable (fun a => increment S 0 (sites (rootSample a z) A)) :=
    (measurable_of_countable (increment S 0)).comp
      ((measurable_sites ha).comp (measurable_rootSample.comp
        (measurable_id.prodMk measurable_const)))
  exact Integrable.of_bound hm.aestronglyMeasurable M
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hs _ _)

theorem Track.amount_eq (h : g.Track n N b e) (hs : StripEntropy S M)
    (hr : r ∈ Ioo b e) (hθ : θ ∈ Ioo 0 (cut n)) :
    g.amount S b (g.tip r θ) =
      rootCost S (g.history b r) (g.tip r θ) -
        rootCost S (g.history b r ∪ g.outerPart b) (g.tip r θ) := by
  have hn := h.large
  have hr' := Ioo_subset_Icc_self hr
  have hu : g.tip r θ ∈ g.upperPart b :=
    h.area_upper ⟨(r,θ),⟨hr,hθ⟩,rfl⟩
  have hv : g.tip r θ ∉ g.outerPart b := disjoint_left.mp (g.disjoint_parts b) hu
  have hh : g.tip r θ ∉ g.history b r := fun hh => h.tip_not_body r hθ
    (stadium_body (by omega : 0 < n) (h.space hr') (h.history_stadium hr' hh))
  have hw := g.window_history b r
  have hvw := g.window_outerPart b
  have hd := hw.union hvw
  rw [rootCost_finite hs.submod hs.site hw hh,rootCost_finite hs.submod hs.site hd
    (fun hz => hz.elim hh hv),← integral_sub (rooted_integrable hs.site hw _)
    (rooted_integrable hs.site hd _)]
  apply integral_congr_ae
  filter_upwards with a
  rw [gain,siteGain_eq,tip_atRadius (h.pos hr') (h.speed_pos hθ),
    sites_union hw.bounded hvw.bounded]

theorem Track.tip_gap (h : g.Track n N b e) (hs : StripEntropy S M)
    (hr : r ∈ Ioo b e) (hθ : θ ∈ Ioo 0 (cut n)) :
    seamDensity S r (g.span r) (rounded n (g.span r) r) θ ≤
      r^2 * g.amount S b (g.tip r θ) := by
  have hr' := Ioo_subset_Icc_self hr
  rw [h.amount_eq hs hr hθ]
  have hh := g.window_history b r
  have hl := rootCost_antitone hs.submod hs.site hh.measurable
    (g.window_stadium r).measurable (h.history_stadium hr') (g.tip r θ)
  have hu := rootCost_antitone hs.submod hs.site (g.window_body n r).measurable
    (hh.union (g.window_outerPart b)).measurable
      (h.history_outer hr' (h.body_envelope hr')) (g.tip r θ)
  rw [stadium,root_shift,tip_sub_anchor] at hl
  rw [body,root_shift,tip_sub_anchor] at hu
  exact mul_le_mul_of_nonneg_left (sub_le_sub hl hu) (sq_nonneg _)

theorem Track.seam_nonneg (h : g.Track n N b e) (hs : StripEntropy S M)
    (hr : r ∈ Icc b e) (θ : ℝ) :
    0 ≤ seamDensity S r (g.span r) (rounded n (g.span r) r) θ := by
  have hn := h.large
  exact seamDensity_nonneg hs (open_rounded _ _ _)
    (tube_subset_rounded (by omega : 0 < n)
      (mul_nonneg zero_le_two (sub_nonneg.mpr (h.space hr))) _) θ

theorem Track.tip_bound (h : g.Track n N b e) (hs : StripEntropy S M)
    (hr : r ∈ Ioo b e) (hθ : θ ∈ Ioo 0 (cut n)) :
    seamDensity S r (g.span r) (rounded n (g.span r) r) θ / r ≤
      8*(n:ℝ)^2 * (r * g.speed θ * g.amount S b (g.tip r θ)) := by
  have hp := h.pos (Ioo_subset_Icc_self hr)
  have hg := h.tip_gap hs hr hθ
  have hn := (h.seam_nonneg hs (Ioo_subset_Icc_self hr) θ).trans hg
  rw [div_le_iff₀ hp]
  refine hg.trans ?_
  have ht := mul_le_mul_of_nonneg_right (h.speed_lower hθ) hn
  linarith only [ht]

end UniqueCFT.Geometry.Crown.Layout
end
