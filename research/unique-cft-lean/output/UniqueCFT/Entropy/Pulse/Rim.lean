module

public import UniqueCFT.Entropy.Pulse.RimEstimate
public import UniqueCFT.Entropy.Pulse.DiskReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The initial rim midpoint is in the closure of a moving arm

The outer boundary is compact. Its pointwise positive spacelike gap from
the midpoint therefore persists for a small initial segment of the
horizontal line in the disk frame.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Set Filter Topology

variable {R L a K u : ℝ} {b c : ℝ → ℝ} {right : Bool}

private theorem dist_eq (right : Bool) (x y : ℝ) :
    (orient right x - orient right y)^2 = (x-y)^2 := by
  cases right
  · simp only [orient_false]
    ring
  · rfl

theorem spacelike_cap (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (hc₀ : c 0 = 0) (hb₀ : b 0 = 0)
    (hR : 0 < R) (hK : 0 ≤ K) (hk : K*R < 1)
    (ha : 0 ≤ a) (hu : |u| ≤ R) (hn : u = 0 → 0 < a) (right : Bool) :
    spacelike (rim R right 0) (cap R right a (b a) (c a) u) := by
  simp only [spacelike, rim, cap, width_zero hR, dist_eq]
  by_cases hz : u = 0
  · rw [hz, width_zero hR]
    exact (sq_pos_of_pos (hn hz)).trans_eq (by ring)
  have hw : (width R u)^2 + u^2 = R^2 := by
    have hv := (pow_le_pow_left₀ (abs_nonneg u) hu 2)
    rw [sq_abs] at hv
    rw [width, Real.sq_sqrt (sub_nonneg.mpr hv), sub_add_cancel]
  have hp := rim_estimate (w := width R u) hc hb hc₀ hb₀ hR hK hk ha hu (Real.sqrt_nonneg _) hw hz
  refine hp.trans_eq ?_
  linarith only [hw]

theorem arm_rim (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (hc₀ : c 0 = 0) (hb₀ : b 0 = 0)
    (hR : 0 < R) (hK : 0 ≤ K) (hk : K*R < 1) (hL : 0 < L) (right : Bool) :
    rim R right 0 ∈ closure (arm R L right b c) := by
  have hl : LipschitzWith ⟨K,hK⟩ b := lipschitzWith_iff_dist_le_mul.mpr
    (fun x y => by simp only [Real.dist_eq]; exact hb x y)
  have hb' : Continuous b := hl.continuous
  have hc' : Continuous c := continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt
  let g (z : ℝ × ℝ) := cap R right (z.2 * L) (b (z.2*L)) (c (z.2*L)) z.1
  have ho := isOpen_spacelike_family (isCompact_boundary R)
    (f := g) (by unfold g cap; fun_prop)
  have hm : ∀ z ∈ boundary R, spacelike (rim R right 0) (g z) := by
    intro z hz
    apply spacelike_cap hc hb hc₀ hb₀ hR hK hk (mul_nonneg (boundary_fraction hz).1 hL.le)
    · rcases hz with hz | hz
      · exact abs_le.mpr hz.1
      rcases hz.1 with h | h
      · rw [show z.1 = -R from h, abs_neg, abs_of_pos hR]
      · rw [show z.1 = R from h, abs_of_pos hR]
    · intro h
      rcases hz with hz | hz
      · rwa [show z.2 = 1 from hz.2, one_mul]
      rcases hz.1 with h' | h'
      · exact False.elim (hR.ne (neg_eq_zero.mp ((show z.1 = -R from h').symm.trans h)).symm)
      · exact False.elim (hR.ne (h.symm.trans h'))
  let f (t : ℝ) := plane ((orient right (R+t) : ℝ) : ℂ)
  have hf : Continuous f := by unfold f; fun_prop
  have he : f 0 = rim R right 0 := by simp [f, plane, rim, width_zero hR]
  have ht := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [← he]
  apply mem_closure_of_tendsto ht
  rw [he] at ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hL),
    ht (ho.mem_nhds hm)] with t hp ht' hz
  change 0 < t at hp
  change t < L at ht'
  rw [arm_eq_rawArm R L right hb' hc']
  refine ⟨plane_outside.mpr ?_, ?_, hz⟩
  · simp only [Complex.ofReal_im, Complex.ofReal_re, abs_zero, width_zero hR, orient_twice]
    exact ⟨hR, lt_add_of_pos_right _ hp⟩
  · simp only [f, plane, Complex.ofReal_im, Complex.ofReal_re, width_zero hR,
      orient_twice, mul_zero, add_zero]
    exact add_lt_add_right ht' _

end UniqueCFT.Entropy.Pulse
end
