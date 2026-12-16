module

public import UniqueCFT.Entropy.SweepPath
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compact approximation turns finite disk chains into an exact upper
bound for a connected sweep. The estimate charges only the actual swept
area, even for paths that revisit an earlier disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Metric Filter Bornology
open scoped Topology
variable {S : Finset Site → ℝ} {b r t δ c : ℝ} {A B X : Set ℂ} {x : ℂ}

theorem corrected_le_add (hb : SiteBound S b) (hc : |c| ≤ b)
    (ha : Window A) (hw : Window B) (hab : A ⊆ B) :
    corrected S c B ≤ corrected S c A + volume.real (B \ A) * (2 * b) := by
  have h1 := average_abs_sub_le hb hw ha
  rw [sdiff_eq_empty.mpr hab, measureReal_empty, add_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hc).1
    (measureReal_nonneg (μ := volume) (s := B \ A))
  rw [measureReal_sdiff hab ha.measurable hw.bounded.measure_lt_top.ne] at h1 h2 ⊢
  unfold corrected
  linarith only [(abs_le.mp h1).2,h2]

/-- The interval of radii in the two tangent comparisons can be made
arbitrarily small by refining the finite chain of disk centers. -/
theorem exists_thin (hδ : 0 < δ) (hr : δ < r) : ∃ t, 0 < t ∧ Thin r t δ := by
  let K := 1 + (r + δ) * (4 * r)
  have hr' := hδ.trans hr
  have hK : 1 ≤ K := le_add_of_nonneg_right
    (mul_nonneg (add_nonneg hr'.le hδ.le) (by linarith))
  have hp : 0 < K := zero_lt_one.trans_le hK
  have ht := div_pos hδ hp
  refine ⟨_,ht,ht.le,div_le_self hδ.le hK,hr,?_⟩
  have he := div_mul_cancel₀ δ hp.ne'
  unfold K at *
  linarith only [he]

private theorem Thin.cover_compact (ht : Thin r t δ) (hp : 0 < t) (h : Submodular S)
    (hs : TranslationInvariant S) (hb : SiteBound S b) (hc : IsPreconnected X)
    (ha : Window A) (hA : A ⊆ swept r X) (hx : x ∈ X) (hax : ball x r ⊆ A)
    {K : Set ℂ} (hk : IsCompact K) (hK : K ⊆ swept r X) :
    ∃ V, Window V ∧ V ⊆ swept r X ∧ K ⊆ V ∧
      corrected S (rootMean S (r-δ)) V ≤ corrected S (rootMean S (r-δ)) A := by
  obtain ⟨Y,hY,hy,hy'⟩ := hk.elim_finite_subcover_image
    (b := X) (c := fun u => ball u r) (fun _ _ => isOpen_ball) hK
  obtain ⟨V,hv,_,hV,hF,he⟩ := ht.cover_finset hp h hs hb hc ha hA hx hax hy.toFinset
    (by rwa [hy.coe_toFinset])
  rw [hy.coe_toFinset] at hF
  exact ⟨V,hv,hV,hy'.trans hF,he⟩

theorem Thin.corrected_le (ht : Thin r t δ) (hp : 0 < t) (h : Submodular S)
    (hs : TranslationInvariant S) (hb : SiteBound S b) (hc : IsPreconnected X)
    (hw : Window (swept r X)) (ha : Window A) (hA : A ⊆ swept r X)
    (hx : x ∈ X) (hax : ball x r ⊆ A) :
    corrected S (rootMean S (r-δ)) (swept r X) ≤ corrected S (rootMean S (r-δ)) A := by
  have he : Tendsto (fun ε => corrected S (rootMean S (r-δ)) A + ε * (2*b))
      (𝓝[>] (0 : ℝ)) (𝓝 (corrected S (rootMean S (r-δ)) A)) := by
    have hh : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hh.mul_const (2*b)).const_add (corrected S (rootMean S (r-δ)) A)
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨K,hK,hk,hsmall⟩ := hw.measurable.exists_isCompact_sdiff_lt
    (μ := volume) hw.bounded.measure_lt_top.ne (ENNReal.ofReal_ne_zero_iff.mpr hε)
  obtain ⟨V,hv,hV,hkv,hc'⟩ := ht.cover_compact hp h hs hb hc ha hA hx hax hk hK
  have hvol : volume.real (swept r X \ V) ≤ ε :=
    (ENNReal.toReal_lt_of_lt_ofReal
      ((measure_mono (sdiff_subset_sdiff_right hkv)).trans_lt hsmall)).le
  have hb' : 0 ≤ b := (abs_nonneg _).trans (rootMean_abs_le hb 0)
  exact (corrected_le_add hb (rootMean_abs_le hb _) hv hw hV).trans
    (add_le_add hc' (mul_le_mul_of_nonneg_right hvol (by linarith)))

/-- Moving the disk over any bounded connected set of centers, starting
from a window that already contains one disk. At a continuity radius the
coefficient is exact and independent of the path geometry. -/
theorem connected_sweep_le (h : Submodular S) (hs : TranslationInvariant S) (hb : SiteBound S b)
    (hr : 0 < r) (hg : ContinuousAt (rootMean S) r) (hc : IsPreconnected X)
    (hw : Window (swept r X)) (ha : Window A) (hA : A ⊆ swept r X)
    (hx : x ∈ X) (hax : ball x r ⊆ A) :
    average S (swept r X) - average S A ≤ volume.real (swept r X \ A) * rootMean S r := by
  have hd : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun δ => rootMean S (r-δ)) (𝓝[>] 0) (𝓝 (rootMean S r)) :=
    hg.tendsto.comp (by simpa using hd.const_sub r)
  apply ge_of_tendsto (ht.const_mul _)
  filter_upwards [self_mem_nhdsWithin, hd.eventually (eventually_lt_nhds hr)] with δ hδ hδr
  obtain ⟨t,hp,ht'⟩ := exists_thin hδ hδr
  exact (corrected_le_iff ha hw hA).mp (ht'.corrected_le hp h hs hb hc hw ha hA hx hax)

end UniqueCFT.Entropy.Sweep
end
