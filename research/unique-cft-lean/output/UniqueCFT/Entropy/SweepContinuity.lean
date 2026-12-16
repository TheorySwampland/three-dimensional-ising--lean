module

public import UniqueCFT.Entropy.SweepShell
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuity of the rooted increment at every positive radius. For each
other site there are at most two orientations with a boundary tie. On a
bounded radius interval only finitely many sites need to be considered. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter Metric
open scoped Topology Real
variable {S : Finset Site → ℝ} {b r : ℝ}

private theorem circle_nhds_ne : NeBot (𝓝[≠] (1 : Circle)) := by
  have he : Tendsto Circle.exp (𝓝[>] 0) (𝓝[≠] (1 : Circle)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [Circle.exp_zero] using
        (Circle.exp.continuous.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Real.pi_pos)] with t ht ht'
      rw [mem_compl_singleton_iff]
      intro h
      have him := congrArg (fun a : Circle => (a : ℂ).im) h
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Circle.coe_one, Complex.one_im] at him
      exact (Real.sin_pos_of_pos_of_lt_pi ht ht').ne' him
  exact he.neBot

instance : NullSingletonClass orientation := by
  have : NeBot (𝓝[≠] (1 : Circle)) := circle_nhds_ne
  exact Measure.IsHaarMeasure.nullSingletonClass orientation

/-- Two nonconcentric circles meet in at most two points. -/
theorem finite_ties_radius (w : ℂ) (hw : w ≠ 0) (hr : 0 < r) (s : ℝ) :
    {a : Circle | ‖rotation a w + (r : ℂ)‖ = s}.Finite := by
  let p := (s^2 - r^2 - ‖w‖ ^ 2) / (2*r)
  let q := √(‖w‖ ^ 2 - p^2)
  let E : Set ℂ := {Complex.mk p q, Complex.mk p (-q)}
  have hE : E.Finite := (finite_singleton _).insert _
  have hi : Function.Injective (fun a : Circle => rotation a w) :=
    fun _ _ he => Circle.ext (mul_right_cancel₀ hw he)
  apply (hE.preimage hi.injOn).subset
  intro a ha
  let u := rotation a w
  have h1 : ‖u + (r : ℂ)‖ ^ 2 = s^2 := congrArg (fun x : ℝ => x^2) ha
  have h2 : ‖u‖ ^ 2 = ‖w‖ ^ 2 := by rw [show u = rotation a w from rfl, LinearIsometryEquiv.norm_map]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,add_zero] at h1
  rw [Complex.sq_norm,Complex.normSq_apply] at h2
  have hp : u.re = p := by
    unfold p
    rw [eq_div_iff (show 2*r ≠ 0 by linarith)]
    linarith only [h1,h2]
  have hq : |u.im| = q := by
    unfold q
    rw [show ‖w‖ ^ 2 - p ^ 2 = u.im ^ 2 by rw [← hp]; linarith only [h2],
      Real.sqrt_sq_eq_abs]
  change u ∈ E
  rcases eq_or_eq_neg_of_abs_eq hq with h | h
  · exact Or.inl (Complex.ext hp h)
  · exact Or.inr (Complex.ext hp h)

/-- At fixed distance from the origin, an open disk through the origin
can have at most two other boundary positions. -/
theorem finite_ties (w : ℂ) (hw : w ≠ 0) (hr : 0 < r) :
    {a : Circle | ‖rotation a w + (r : ℂ)‖ = r}.Finite :=
  finite_ties_radius _ hw hr _

theorem ae_no_ties (hr : 0 < r) : ∀ᵐ a ∂orientation,
    ∀ i : Site, i ≠ 0 → ‖rotation a (embed i) + (r : ℂ)‖ ≠ r := by
  rw [ae_all_iff]
  intro i
  by_cases hi : i = 0
  · exact Eventually.of_forall fun _ hn => (hn hi).elim
  have hw : embed i ≠ 0 := fun he => hi (embed_injective (he.trans (map_zero embed).symm))
  have he : ∀ᵐ a ∂orientation, ‖rotation a (embed i) + (r : ℂ)‖ ≠ r := by
    rw [ae_iff]
    simpa only [not_not] using (finite_ties _ hw hr).measure_zero orientation
  exact he.mono fun _ h _ => h

/-- A random orientation almost surely misses a fixed circle when
the center of rotation is distinct from the center of that circle. -/
theorem ae_avoid_circle {z c : ℂ} (hz : z ≠ c) :
    ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 → dist (z + rotation a (embed i)) c ≠ r := by
  let b := direction (z-c)
  let d := ‖z-c‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hb : (d : ℂ) * b = z-c := norm_mul_direction _
  rw [ae_all_iff]
  intro i
  by_cases hi : i = 0
  · exact Eventually.of_forall fun _ hn => (hn hi).elim
  have hw : embed i ≠ 0 := fun he => hi (embed_injective (he.trans (map_zero embed).symm))
  have hinj : Function.Injective (fun a : Circle => b⁻¹ * a) := mul_right_injective _
  have ht := ((finite_ties_radius _ hw hd r).preimage hinj.injOn).measure_zero orientation
  filter_upwards [ae_iff.mpr (show orientation {a | ¬ (a ∉
      (fun a : Circle => b⁻¹ * a) ⁻¹' {a | ‖rotation a (embed i) + (d : ℂ)‖ = r})} = 0
    by simpa only [not_not, ofPred_mem_eq] using ht)] with a ha
  intro _ he
  apply ha
  change ‖rotation (b⁻¹ * a) (embed i) + (d : ℂ)‖ = r
  rw [← (rotation b).norm_map, map_add,
    show rotation b (rotation (b⁻¹ * a) (embed i)) = rotation a (embed i) by
      simp only [rotation_apply, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, one_mul],
    rotation_apply b, mul_comm (b : ℂ) (d : ℂ), hb]
  rw [← he, dist_eq_norm]
  congr 1
  abel

/-- Root the orientation at an arbitrary point of a positive circle. -/
theorem ae_no_ties_at {z c : ℂ} (hr : 0 < r) (hz : dist z c = r) :
    ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 → dist (z + rotation a (embed i)) c ≠ r :=
  ae_avoid_circle (dist_pos.mp (hz.symm ▸ hr))

private theorem tangentSites_box (a : Circle) {t R : ℝ} (ht : t ≤ R) :
    tangentSites a 1 t ⊆ box (R+R) := by
  intro i hi
  rw [mem_tangentSites, Circle.coe_one, mul_one] at hi
  have hp : 0 < t := (norm_nonneg _).trans_lt hi
  have hn := norm_sub_le (rotation a (embed i) + (t : ℂ)) (t : ℂ)
  rw [add_sub_cancel_right, LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp] at hn
  exact mem_box_of_norm_le (hn.trans (add_le_add (hi.le.trans ht) ht))

theorem ae_eventually_tangentSites (hr : 0 < r) :
    ∀ᵐ a ∂orientation, ∀ᶠ t in 𝓝 r, tangentSites a 1 t = tangentSites a 1 r := by
  filter_upwards [ae_no_ties hr] with a ha
  let T := box (r+1+(r+1))
  have ht : ∀ᶠ t in 𝓝 r, ∀ i ∈ T, i ∈ tangentSites a 1 t ↔ i ∈ tangentSites a 1 r := by
    apply (eventually_all_finset T).mpr
    intro i _
    by_cases h : i = 0
    · simp only [h,zero_notMem_tangentSites,iff_self, eventually_true]
    have hc : ContinuousAt (fun t : ℝ => ‖rotation a (embed i) + (t : ℂ)‖) r :=
      (continuous_const.add Complex.continuous_ofReal).norm.continuousAt
    simp only [mem_tangentSites,Circle.coe_one,mul_one]
    rcases lt_or_gt_of_ne (ha i h) with hlt | hgt
    · filter_upwards [hc.eventually_lt continuousAt_id hlt] with t ht
      exact iff_of_true ht hlt
    · filter_upwards [continuousAt_id.eventually_lt hc hgt] with t ht
      exact iff_of_false ht.not_gt hgt.not_gt
  have hR : r < r+1 := by linarith
  filter_upwards [ht,eventually_lt_nhds hR] with t ht htr
  ext i
  exact ⟨fun hi => (ht i (tangentSites_box a htr.le hi)).mp hi,
    fun hi => (ht i (tangentSites_box a hR.le hi)).mpr hi⟩

/-- Arbitrary positive radii, including radii chosen along a subsequence.
There is no exceptional radius after orientation averaging. -/
theorem rootMean_continuousAt (hb : SiteBound S b) (hr : 0 < r) :
    ContinuousAt (rootMean S) r := by
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun t a => root S t a 1) (f := fun a => root S r a 1) (μ := orientation) (fun _ => b)
  · exact Eventually.of_forall fun t => (integrable_root hb t 1).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs]
      exact root_abs_le hb t a 1
  · exact integrable_const _
  · filter_upwards [ae_eventually_tangentSites hr] with a ha
    exact tendsto_const_nhds.congr' (ha.mono fun _ he => congrArg (increment S 0) he.symm)

end UniqueCFT.Entropy.Sweep
end
