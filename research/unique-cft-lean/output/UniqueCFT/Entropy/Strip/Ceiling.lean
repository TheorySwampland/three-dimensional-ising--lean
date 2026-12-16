module

public import UniqueCFT.Entropy.Strip.Buffer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The strip ceiling from one fixed buffer

A fixed buffer thickness suffices for a uniform bound on entropy per
unit length. The width-dependent error is divided by the length first.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology
variable {S : Finset Site → ℝ} {b D L w C d : ℝ}

/-- Limiting entropy per unit length as the strip widens. -/
def stripCeiling (S : Finset Site → ℝ) : ℝ := sSup (stripRate S '' Ioi 0)

/-- The information rate obtained by subtracting the finite-width entropy. -/
def stripGap (S : Finset Site → ℝ) (w : ℝ) : ℝ := stripCeiling S - stripRate S w

theorem average_le_area (hb : SiteBound S b) (h₀ : S ∅ = 0)
    {A : Set ℂ} (ha : Window A) : average S A ≤ volume.real A * b := by
  have he : Window (∅ : Set ℂ) := ⟨MeasurableSet.empty, ha.bounded.subset (empty_subset _)⟩
  have hz (ω : Circle × ℂ) : sites ω ∅ = ∅ := by
    ext i
    simp only [mem_sites he.bounded, notMem_empty, Finset.notMem_empty]
  have hv : average S ∅ = 0 := by simp [average, hz, h₀]
  simpa only [hv, measureReal_empty, sub_zero] using
    average_sub_le_of_subset hb he ha (empty_subset _)

theorem twice_average_le_exterior (hb : SiteBound S b) (h₀ : S ∅ = 0)
    {A K : Set ℂ} (ha : Window A) (hk : Window K) (hs : A ⊆ K) :
    2 * average S A ≤ exteriorCost S A K + 2 * (volume.real K - volume.real A) * b := by
  have h₁ := average_abs_sub_le hb ha hk
  have h₂ := average_le_area hb h₀ (hk.sdiff ha)
  rw [sdiff_eq_empty.mpr hs, measureReal_empty, zero_add,
    measureReal_sdiff hs ha.measurable hk.bounded.measure_lt_top.ne] at h₁
  rw [measureReal_sdiff hs ha.measurable hk.bounded.measure_lt_top.ne] at h₂
  unfold exteriorCost
  linarith only [(le_abs_self _).trans h₁, h₂]

theorem BufferedExterior.twice_cost (he : BufferedExterior S C d)
    (hs : TranslationInvariant S) (hb : SiteBound S b) (h₀ : S ∅ = 0)
    (hD : 0 < D) (hd : d ≤ D) (hw : 0 < w) :
    ∀ᶠ L in atTop, 2 * stripCost S w L ≤
      (C / D + 4 * D * b) * L + (C + 4 * D * w * b) := by
  filter_upwards [he.eventually_le hb hD hd hw, eventually_ge_atTop (0 : ℝ)] with l ha hl
  have ht := twice_average_le_exterior hb h₀ (window_band 0 w l) (window_band (-D) (w+D) l)
    (gap_in_band hD.le w l)
  rw [area_band (by linarith : -D ≤ w+D) hl, area_band hw.le hl,
    average_band hs, sub_zero] at ht
  apply ht.trans
  apply (add_le_add_left ha _).trans
  exact le_of_eq (by field_simp; ring)

/-- Each positive width can use the very same fixed buffer D. -/
theorem BufferedExterior.rate_bound (he : BufferedExterior S C d)
    (h : Submodular S) (hs : TranslationInvariant S) (hp : ∀ s, 0 ≤ S s)
    (hb : SiteBound S b) (h₀ : S ∅ = 0) (hD : 0 < D) (hd : d ≤ D) (hw : 0 < w) :
    stripRate S w ≤ (C / D + 4 * D * b) / 2 := by
  have ht := (tendsto_stripRate h hs hp hb hw.le).const_mul 2
  have hz := (tendsto_const_nhds (x := C + 4 * D * w * b)).div_atTop
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hu := hz.const_add (C / D + 4 * D * b)
  rw [add_zero] at hu
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
  apply le_of_tendsto_of_tendsto ht hu
  filter_upwards [he.twice_cost hs hb h₀ hD hd hw, eventually_gt_atTop (0:ℝ)] with l hℓ hl
  have hh := div_le_div_of_nonneg_right hℓ hl.le
  simpa only [id_eq, add_div, mul_div_cancel_right₀ _ hl.ne', mul_div_assoc] using hh

theorem BufferedExterior.rate_bddAbove (he : BufferedExterior S C d)
    (h : Submodular S) (hs : TranslationInvariant S) (hp : ∀ s, 0 ≤ S s)
    (hb : SiteBound S b) (h₀ : S ∅ = 0) : BddAbove (stripRate S '' Ioi 0) := by
  obtain ⟨D, hD⟩ := exists_gt (max 0 d)
  obtain ⟨hpos, hd⟩ := max_lt_iff.mp hD
  refine ⟨(C / D + 4 * D * b) / 2, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact he.rate_bound h hs hp hb h₀ hpos hd.le hw

theorem stripGap_nonneg (hbd : BddAbove (stripRate S '' Ioi 0)) (hw : 0 < w) :
    0 ≤ stripGap S w :=
  sub_nonneg.mpr (le_csSup hbd (mem_image_of_mem _ hw))

theorem tendsto_stripCeiling (hm : MonotoneOn (stripRate S) (Ioi 0))
    (hbd : BddAbove (stripRate S '' Ioi 0)) :
    Tendsto (stripRate S) atTop (𝓝 (stripCeiling S)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨_, ⟨w, hw, rfl⟩, hwx⟩ :=
      exists_lt_of_lt_csSup (Set.nonempty_Ioi.image (stripRate S)) hx
    filter_upwards [eventually_ge_atTop w] with y hy
    exact hwx.trans_le (hm hw ((show 0 < w from hw).trans_le hy) hy)
  · intro x hx
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    exact lt_of_le_of_lt (le_csSup hbd (mem_image_of_mem _ hy)) hx

end UniqueCFT.Entropy.Sweep
end
