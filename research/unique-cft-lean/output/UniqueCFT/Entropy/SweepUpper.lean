module

public import UniqueCFT.Entropy.SweepAnnulus
public import UniqueCFT.Entropy.SweepLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the area coefficient from long rectangles. First let the
number of tiles tend to infinity at fixed dimensions. Then take the length
limit and remove the radial excess before sending the width to infinity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Filter Set Metric
open scoped Topology Real
variable {S : Finset Site → ℝ} {b C d w ε L : ℝ}

private theorem tendsto_at_testRadius
    (ht : Tendsto (fun r => diskCost S r / r) atTop (𝓝 (diskSlope S)))
    (hL : 1 < L) (w : ℝ) :
    Tendsto (fun n : ℕ => diskCost S (testRadius L n + w) / n)
      atTop (𝓝 (diskSlope S * radiusUnit L)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n => testRadius L n + w) atTop atTop :=
    tendsto_atTop_add_const_right _ w (hn.const_mul_atTop (radiusUnit_pos hL))
  have hq : Tendsto (fun n : ℕ => (testRadius L n + w) / n) atTop (𝓝 (radiusUnit L)) := by
    have hq' := ((tendsto_const_nhds (x := w)).div_atTop hn).const_add (radiusUnit L)
    rw [add_zero] at hq'
    refine hq'.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℝ))] with n hn'
    rw [testRadius, add_div, mul_div_cancel_right₀ _ hn'.ne']
  refine ((ht.comp hr).mul hq).congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℝ))] with n hn'
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn'.ne']

theorem DiskExterior.annulus_limit (hd : DiskExterior S C d)
    (h : Submodular S) (hs : TranslationInvariant S)
    (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) (hb : SiteBound S b)
    (ht : Tendsto (fun r => diskCost S r / r) atTop (𝓝 (diskSlope S)))
    (hL : 1 < L) (hw : 0 < w) (hw' : d ≤ w) (hε : 0 < ε) :
    (2 * diskSlope S - C/w) * radiusUnit L ≤
      stripCost S (w+ε) L + (w + L*ε)*b := by
  have h1 := tendsto_at_testRadius ht hL 0
  simp only [add_zero] at h1
  have h2 := tendsto_at_testRadius ht hL w
  have h3 : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := ((h1.add h2).sub h3).sub_const (C/w * radiusUnit L)
  rw [sub_zero, ← two_mul, ← mul_assoc, ← sub_mul] at he
  apply le_of_tendsto he
  filter_upwards [eventually_annulus_bound h hs h₀ hp hb hL hw hε,
    eventually_gt_atTop (0 : ℕ)] with n hA hn
  have hu := hd _ _ (testRadius_pos hL hn) hw hw'
  unfold exteriorCost at hu
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [sub_le_iff_le_add, ← add_div, ← sub_div, div_le_iff₀ hn']
  unfold diskCost
  unfold testRadius at *
  rw [show C * (1 + radiusUnit L * n / w) = C + C/w * radiusUnit L * n by ring] at hu
  linarith only [hA,hu]

/-- Comparison at fixed width after sending the tangential length to
infinity. The residual radial thickness ε is still arbitrary. -/
theorem DiskExterior.length_limit (hd : DiskExterior S C d)
    (h : Submodular S) (hs : TranslationInvariant S)
    (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) (hb : SiteBound S b)
    (ht : Tendsto (fun r => diskCost S r / r) atTop (𝓝 (diskSlope S)))
    (hw : 0 < w) (hw' : d ≤ w) (hε : 0 < ε) :
    (2 * diskSlope S - C/w) / (2*π) ≤ stripRate S (w+ε) + ε*b := by
  let A := (2 * diskSlope S - C/w) / (2*π)
  have h1 := tendsto_stripRate h hs hp hb (add_pos hw hε).le
  have h2 : Tendsto (fun L : ℝ => (w*b + A)/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 := (h1.add_const (ε*b)).add h2
  rw [add_zero] at h3
  apply ge_of_tendsto h3
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  have hm := hd.annulus_limit h hs h₀ hp hb ht hL hw hw' hε
  rw [show (2 * diskSlope S - C/w) * radiusUnit L = A * (L-1) by
    unfold A radiusUnit
    ring] at hm
  change A ≤ _
  rw [add_right_comm, ← add_div, ← sub_le_iff_le_add, le_div_iff₀ (zero_lt_one.trans hL)]
  linarith only [hm]

/-- Every width scale has a direct upper estimate from the annular cost.
The limiting strip rate is approached from below with an inverse-width error. -/
theorem DiskExterior.strip_estimate (hd : DiskExterior S C d)
    (h : Submodular S) (hs : TranslationInvariant S)
    (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) (hb : SiteBound S b)
    (ht : Tendsto (fun r => diskCost S r / r) atTop (𝓝 (diskSlope S)))
    (hw : 0 < w) (hw' : 2*d ≤ w) :
    diskSlope S ≤ π * stripRate S w + C/w := by
  have h1 : Tendsto (fun ε : ℝ => stripRate S w + ε*b) (𝓝[>] 0) (𝓝 (stripRate S w)) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.mul_const b).const_add (stripRate S w)
  have hw₂ : 0 < w / 2 := by linarith
  have h2 : (2 * diskSlope S - C/(w/2)) / (2*π) ≤ stripRate S w := by
    apply ge_of_tendsto h1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hw₂)]
      with ε hε hε'
    have hε'' : 0 < ε := hε
    have hε₁ : ε < w / 2 := hε'
    have hl := hd.length_limit h hs h₀ hp hb ht hw₂ (by linarith) hε''
    exact hl.trans (add_le_add_left (stripRate_monotone h hs hp hb
      (show 0 < w/2+ε by linarith) hw (by linarith)) _)
  rw [div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos), show C/(w/2) = 2*(C/w) by ring] at h2
  linarith only [h2]

theorem DiskExterior.diskSlope_eq (hd : DiskExterior S C d)
    (h : Submodular S) (hs : TranslationInvariant S)
    (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) (hb : SiteBound S b)
    (he : ExteriorMonotone S) :
    diskSlope S = π * stripCeiling S := by
  have ht := (hd.limit h hs hb he h₀ hp).1
  have hm := stripRate_monotone h hs hp hb
  have hu := tendsto_stripCeiling hm (stripRate_bddAbove_of_diskSlope h hs hb hp ht)
  have hz : Tendsto (fun w : ℝ => C/w) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hv := (hu.const_mul π).add hz
  rw [add_zero] at hv
  apply le_antisymm _ (stripCeiling_le_diskSlope h hs hb hp ht)
  apply ge_of_tendsto hv
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2*d)] with w hw hw'
  exact hd.strip_estimate h hs h₀ hp hb ht hw hw'

theorem DiskExterior.stripGap_le (hd : DiskExterior S C d)
    (h : Submodular S) (hs : TranslationInvariant S)
    (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) (hb : SiteBound S b)
    (he : ExteriorMonotone S) (hw : 0 < w) (hw' : 2*d ≤ w) :
    π * stripGap S w ≤ C/w := by
  have ht := hd.strip_estimate h hs h₀ hp hb (hd.limit h hs hb he h₀ hp).1 hw hw'
  rw [hd.diskSlope_eq h hs h₀ hp hb he] at ht
  rw [stripGap,mul_sub]
  linarith only [ht]

end UniqueCFT.Entropy.Sweep
end
