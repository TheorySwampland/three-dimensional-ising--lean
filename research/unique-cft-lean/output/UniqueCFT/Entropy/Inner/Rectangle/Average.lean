module

public import UniqueCFT.Entropy.Inner.Rectangle.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Averaging the two translated tube readings and the common middle
rectangle over exactly the same lattice origin and orientation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open MeasureTheory Set

variable {S : Finset Site → ℝ} {s C : ℝ}

private theorem integrable_cmi (S : Finset Site → ℝ) {A B D : Set ℂ}
    (ha : Window A) (hb : Window B) (hd : Window D) :
    Integrable (fun ω => cmi S (sites ω A) (sites ω B) (sites ω D)) law := by
  have h := (((integrable_sites S (ha.union hb)).add
    (integrable_sites S (hb.union hd))).sub (integrable_sites S hb)).sub
      (integrable_sites S ((ha.union hb).union hd))
  simpa only [Pi.add_def, Pi.sub_def, sites_union (ha.union hb).bounded hd.bounded,
    sites_union ha.bounded hb.bounded, sites_union hb.bounded hd.bounded] using! h

theorem window_lift (s : ℝ) (j : Bool) (a b : ℝ) : Window (lifted s j a b) := by
  have h := window_tube (10*s) a b
  refine ⟨h.measurable.preimage (measurable_id.sub measurable_const), ?_⟩
  obtain ⟨R,hR⟩ := h.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖center s j‖, fun z hz => ?_⟩
  exact (norm_le_norm_sub_add z (center s j)).trans (add_le_add (hR _ hz) le_rfl)

private theorem sample_integrable (S : Finset Site → ℝ) (s : ℝ) (j : Bool) :
    Integrable (localCost S s j) law :=
  integrable_cmi S ((window_lift s j _ _).sdiff (window_lift s j 0 0)) (window_lift s j 0 0)
    ((window_lift s j _ _).sdiff (window_lift s j 0 0))

private theorem local_average (ht : TranslationInvariant S) (hs : 0 < s) (j : Bool) :
    (∫ ω, localCost S s j ω ∂law) = contact S (10*s) (1000*(10*s)) (1000*(10*s)) := by
  let L := 1000*(10*s)
  have hl : 0 ≤ L := by unfold L; positivity
  have hl' : lifted s j 0 0 ⊆ lifted s j (-L) 0 :=
    fun _ hz => tube_mono (neg_nonpos.mpr hl) le_rfl _ hz
  have hr' : lifted s j 0 0 ⊆ lifted s j 0 L :=
    fun _ hz => tube_mono le_rfl hl _ hz
  have he (a b : ℝ) : average S (lifted s j a b) = average S (tube (10*s) a b) :=
    average_translate ht (window_tube _ _ _) (window_lift _ _ _ _) (-center s j)
      (fun z => by rw [neg_add_eq_sub]; rfl)
  have hu : lifted s j (-L) 0 ∪ lifted s j 0 L = lifted s j (-L) L := by
    ext z
    change z - center s j ∈ tube (10*s) (-L) 0 ∪ tube (10*s) 0 L ↔ _
    rw [tube_union (neg_nonpos.mpr hl) le_rfl hl]
    rfl
  unfold localCost left right disk contact
  rw [integral_cmi_sdiff S (window_lift s j (-L) 0) (window_lift s j 0 0)
    (window_lift s j 0 L) hl' hr', hu, he, he, he, he,
    integral_cmi_sdiff S (window_tube _ (-L) 0) (window_tube _ 0 0) (window_tube _ 0 L)
      (tube_mono (neg_nonpos.mpr hl) le_rfl _) (tube_mono le_rfl hl _),
    tube_union (neg_nonpos.mpr hl) le_rfl hl]

private theorem panel_average (S : Finset Site → ℝ) (hs : 0 < s) :
    (∫ ω, gap S s ω ∂law) = wingGap S (panel s false) (panel s true) := by
  have he : middle s = panel s false ∩ panel s true := by
    ext z
    simp only [middle, panel, Bool.false_eq_true, ite_false, ite_true, mem_inter_iff, mem_strip]
    grind
  have hA : Window (panel s false) := window_strip _ _ _
  have hB : Window (panel s true) := window_strip _ _ _
  rw [wingGap, ← he]
  exact integral_cmi_sdiff S hA (window_strip _ _ _) hB (he.le.trans inter_subset_left)
    (he.le.trans inter_subset_right)

theorem average_le (h : Submodular S) (ht : TranslationInvariant S) (hp : ∀ t, 0 ≤ S t)
    (hs : 0 < s) (hω : ∀ ω, gap S s ω ≤ C + localCost S s true ω + localCost S s false ω) :
    wingGap S (panel s false) (panel s true) ≤ C + 2 * excess S (10*s) (1000*(10*s)) := by
  have ha : Window (panel s false) := window_strip _ _ _
  have hb : Window (panel s true) := window_strip _ _ _
  have hm : Window (middle s) := window_strip _ _ _
  have hg : Integrable (gap S s) law := integrable_cmi S (ha.sdiff hm) hm (hb.sdiff hm)
  have hx := sample_integrable S s true
  have hy := sample_integrable S s false
  have hc : Integrable (fun _ => C) law := integrable_const _
  have hi : Integrable (fun ω => C + localCost S s true ω) law := hc.add hx
  have hu := integral_mono hg (hi.add hy) hω
  simp only [Pi.add_def] at hu
  rw [panel_average S hs, integral_add hi hy, integral_add hc hx, integral_const,
    probReal_univ, one_smul, local_average ht hs true, local_average ht hs false] at hu
  have hl : 0 ≤ 1000 * (10*s) := by positivity
  linarith only [hu, contact_le_excess h ht hp (10*s) hl hl]

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
