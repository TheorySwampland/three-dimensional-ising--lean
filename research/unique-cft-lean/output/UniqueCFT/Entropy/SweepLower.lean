module

public import UniqueCFT.Entropy.SweepMonotone
public import UniqueCFT.Entropy.TubeContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The disk coefficient dominates every finite-width strip rate.
In particular, the existence of a separated-disk estimate alone implies
boundedness of the strip rates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter
open scoped Topology
variable {S : Finset Site → ℝ} {b C d w x y : ℝ}

/-- Integrating the nonnegative contact rate gives a disk increment bound
for every fixed width up to twice the initial radius. -/
theorem stripRate_le_increment (h : Submodular S) (hs : TranslationInvariant S)
    (hb : SiteBound S b) (hp : ∀ t, 0 ≤ S t) (hw : 0 < w)
    (hx : w ≤ 2*x) (hxy : x ≤ y) :
    Real.pi * stripRate S w * (y-x) ≤ diskCost S y - diskCost S x := by
  have hx' : 0 < x := by linarith
  have ha := diskCost_ac hb hx'.le hxy
  rw [← ha.integral_deriv_eq_sub, mul_comm, ← smul_eq_mul,
    ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_ae_restrict hxy intervalIntegrable_const
    ha.intervalIntegrable_deriv
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [ae_continuousAt_rootMean h hb] with t ht hmem
  have ht' := hx'.trans_le hmem.1
  have hg := straightSweep_of_continuousAt h hs hp hb ht' ht
  have hm := stripRate_monotone h hs hp hb (show w ∈ Ioi 0 from hw)
    (show 2*t ∈ Ioi 0 from show 0 < 2*t by linarith)
    (by linarith [hmem.1])
  rw [hg.disk_deriv_eq]
  exact mul_le_mul_of_nonneg_left (hm.trans (le_add_of_nonneg_left hg.nonneg)) Real.pi_pos.le

theorem stripRate_le_diskSlope (h : Submodular S) (hs : TranslationInvariant S)
    (hb : SiteBound S b) (hp : ∀ t, 0 ≤ S t)
    (ht : Tendsto (fun r => diskCost S r / r) atTop (𝓝 (diskSlope S))) (hw : 0 < w) :
    Real.pi * stripRate S w ≤ diskSlope S := by
  have hh : Tendsto (fun r : ℝ => (Real.pi * stripRate S w * w - diskCost S w) / r)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hu := ht.add hh
  rw [add_zero] at hu
  apply ge_of_tendsto hu
  filter_upwards [eventually_ge_atTop w] with r hr
  have hi := stripRate_le_increment h hs hb hp hw (by linarith : w ≤ 2*w) hr
  rw [← add_div, le_div_iff₀ (hw.trans_le hr)]
  linarith only [hi]

theorem stripRate_bddAbove_of_diskSlope (h : Submodular S) (hs : TranslationInvariant S)
    (hb : SiteBound S b) (hp : ∀ t, 0 ≤ S t)
    (ht : Tendsto (fun r => diskCost S r / r) atTop (𝓝 (diskSlope S))) :
    BddAbove (stripRate S '' Ioi 0) := by
  refine ⟨diskSlope S / Real.pi, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [le_div_iff₀ Real.pi_pos, mul_comm]
  exact stripRate_le_diskSlope h hs hb hp ht hu

theorem stripCeiling_le_diskSlope (h : Submodular S) (hs : TranslationInvariant S)
    (hb : SiteBound S b) (hp : ∀ t, 0 ≤ S t)
    (ht : Tendsto (fun r => diskCost S r / r) atTop (𝓝 (diskSlope S))) :
    Real.pi * stripCeiling S ≤ diskSlope S := by
  have hu := tendsto_stripCeiling (stripRate_monotone h hs hp hb)
    (stripRate_bddAbove_of_diskSlope h hs hb hp ht)
  apply le_of_tendsto (hu.const_mul Real.pi)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  exact stripRate_le_diskSlope h hs hb hp ht hw

end UniqueCFT.Entropy.Sweep
end
