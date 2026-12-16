module

public import UniqueCFT.Entropy.SweepScale
public import UniqueCFT.Entropy.SweepDisk
public import UniqueCFT.Entropy.SweepIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform control of the area coefficient of disk entropy. The only
large-scale hypothesis is the separated-disk information estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter
open scoped Interval Topology
variable {S : Finset Site → ℝ} {b C d R r : ℝ}

/-- The perimeter-normalized disk cost after the loop correction. -/
def diskRatio (S : Finset Site → ℝ) (C r : ℝ) : ℝ :=
  (diskCost S r - 141*C/4) / r

/-- Entropy per unit radius in the large-disk limit. -/
def diskSlope (S : Finset Site → ℝ) : ℝ :=
  limUnder atTop (fun r => diskCost S r / r)

theorem diskRatio_rayAC (hb : SiteBound S b) (C : ℝ) (hr : 0 < R) : RayAC (diskRatio S C) R := by
  intro x y hx hxy
  have hi : ContDiffOn ℝ 1 (fun t : ℝ => t⁻¹) (uIcc x y) := by
    rw [uIcc_of_le hxy]
    exact contDiffOn_id.inv (fun _ ht => ((hr.trans_le hx).trans_le ht.1).ne')
  have hc : AbsolutelyContinuousOnInterval (fun _ => 141*C/4) x y :=
    contDiffOn_const.absolutelyContinuousOnInterval
  rw [show diskRatio S C = fun t => (diskCost S t - 141*C/4) * t⁻¹ from
    funext fun _ => div_eq_mul_inv _ _]
  exact ((diskCost_ac hb (hr.le.trans hx) hxy).fun_sub hc).fun_mul hi.absolutelyContinuousOnInterval

theorem diskRatio_hasDerivAt (C : ℝ) (hr : 0 < r) (hg : DifferentiableAt ℝ (diskCost S) r) :
    HasDerivAt (diskRatio S C)
      ((deriv (diskCost S) r * r - (diskCost S r - 141*C/4)) / r^2) r := by
  have ht := (hg.hasDerivAt.sub_const (141*C/4)).fun_div (hasDerivAt_id' r) hr.ne'
  rw [mul_one] at ht
  exact ht

theorem DiskExterior.ratio_bound (hd : DiskExterior S C d)
    (hb : SiteBound S b) (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) :
    ∃ M, ∀ r, 1 ≤ r → |diskRatio S C r| ≤ M := by
  obtain ⟨M,hM⟩ := hd.linear_bound hb h₀
  refine ⟨M + |141*C/4|,?_⟩
  intro r hr
  have hr' := zero_lt_one.trans_le hr
  have hv : 0 ≤ diskCost S r := average_nonneg hp _
  rw [diskRatio, abs_div, abs_of_pos hr', div_le_iff₀ hr', add_mul]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg hv]
  exact add_le_add (hM r hr) (le_mul_of_one_le_right (abs_nonneg _) hr)

theorem DiskExterior.ratio_monotone (hd : DiskExterior S C d) (h : Submodular S)
    (hs : TranslationInvariant S) (hb : SiteBound S b) (he : ExteriorMonotone S)
    (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) :
    MonotoneOn (diskRatio S C) (Ici (max 1 (4*d))) := by
  have hr : 0 < max 1 (4*d) := zero_lt_one.trans_le (le_max_left _ _)
  apply (diskRatio_rayAC hb C hr).monotone_of_dilation hr
  · obtain ⟨M,hM⟩ := hd.ratio_bound hb h₀ hp
    exact ⟨M,fun _ hx => hM _ ((le_max_left _ _).trans hx)⟩
  · filter_upwards [ae_continuousAt_rootMean h hb] with r hg hx
    have hr' := hr.trans_le hx
    have hw : d ≤ r/4 := by linarith [(le_max_right 1 (4*d)).trans hx]
    have hi := hd.differential h hs hb he hr' hw hg
    have ht := diskRatio_hasDerivAt C hr'
      (diskCost_hasDerivAt h hs hb hr' hg).differentiableAt
    rw [ht.deriv, diskRatio, diskRatio]
    field_simp
    linarith only [hi]

private theorem monotone_limit {f : ℝ → ℝ} (hm : MonotoneOn f (Ici R))
    (hb : ∃ M, ∀ r, R ≤ r → |f r| ≤ M) :
    ∃ a, Tendsto f atTop (𝓝 a) ∧ ∀ r, R ≤ r → f r ≤ a := by
  let A := f '' Ici R
  obtain ⟨M,hM⟩ := hb
  have ha : BddAbove A := by
    refine ⟨M,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact (abs_le.mp (hM r hr)).2
  have hu (r : ℝ) (hr : R ≤ r) : f r ≤ sSup A := le_csSup ha (mem_image_of_mem _ hr)
  refine ⟨sSup A, tendsto_order.mpr ⟨?_,?_⟩, hu⟩
  · intro x hx
    obtain ⟨_,⟨y,hy,rfl⟩,hx'⟩ := exists_lt_of_lt_csSup (show A.Nonempty from nonempty_Ici.image _) hx
    filter_upwards [eventually_ge_atTop y] with r hr
    exact hx'.trans_le (hm hy ((show R ≤ y from hy).trans hr) hr)
  · intro x hx
    filter_upwards [eventually_ge_atTop R] with r hr
    exact (hu r hr).trans_lt hx

/-- The normalized cost converges and every corrected finite ratio on the
same ray is at most this limit. -/
theorem DiskExterior.limit (hd : DiskExterior S C d) (h : Submodular S)
    (hs : TranslationInvariant S) (hb : SiteBound S b) (he : ExteriorMonotone S)
    (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) :
    Tendsto (fun r => diskCost S r / r) atTop (𝓝 (diskSlope S)) ∧
    ∀ r, max 1 (4*d) ≤ r → diskCost S r ≤ diskSlope S * r + 141*C/4 := by
  obtain ⟨M,hM⟩ := hd.ratio_bound hb h₀ hp
  obtain ⟨a,ha,hu⟩ := monotone_limit (hd.ratio_monotone h hs hb he h₀ hp)
    ⟨M,fun r hr => hM r ((le_max_left _ _).trans hr)⟩
  have ht : Tendsto (fun r => diskCost S r / r) atTop (𝓝 a) := by
    have h₁ : Tendsto (fun r : ℝ => (141*C/4) / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [diskRatio, sub_div, sub_add_cancel, add_zero] using ha.add h₁
  rw [diskSlope, ht.limUnder_eq]
  refine ⟨ht,?_⟩
  intro r hr
  have hr' := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  exact sub_le_iff_le_add.mp ((div_le_iff₀ hr').mp (hu r hr))

theorem DiskExterior.derivative_lower (hd : DiskExterior S C d) (h : Submodular S)
    (hs : TranslationInvariant S) (hb : SiteBound S b) (he : ExteriorMonotone S)
    (h₀ : S ∅ = 0) (hp : ∀ t, 0 ≤ S t) :
    ∀ᵐ r ∂volume, max 1 (4*d) < r → -141*C/4 ≤ r * deriv (diskCost S) r - diskCost S r := by
  filter_upwards [ae_continuousAt_rootMean h hb] with r hg hr
  have hr' := zero_lt_one.trans ((le_max_left _ _).trans_lt hr)
  have hi := (hd.ratio_monotone h hs hb he h₀ hp).derivWithin_nonneg (x := r)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hr),
    (diskRatio_hasDerivAt C hr' (diskCost_hasDerivAt h hs hb hr' hg).differentiableAt).deriv,
    le_div_iff₀ (sq_pos_of_pos hr')] at hi
  linarith only [hi]

end UniqueCFT.Entropy.Sweep
end
