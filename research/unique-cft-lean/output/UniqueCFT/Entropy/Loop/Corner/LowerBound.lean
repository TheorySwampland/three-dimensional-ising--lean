module

public import UniqueCFT.Entropy.Loop.Corner.Lower
public import UniqueCFT.Entropy.Loop.Corner.Sharp
public import UniqueCFT.Entropy.Loop.Corner.Integrable
public import UniqueCFT.Entropy.Loop.TorqueBracket
import Mathlib.Tactic.Linarith

/-! The half-disk majorant holds for one-sided increments. The finite
comparison disk gives the upper bound and exterior decay bounds the
increment from below by the symmetric pressure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real TwoSided Inner.Polygon Metric

variable {S : Finset Site → ℝ} {M β x r K : ℝ} {C : Set ℂ} {z : ℂ}

theorem lower_half_le (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hc : MeasurableSet C) (a : Circle)
    (ht : ∀ w ∈ Step.halfDisk r, rotation a w + z ∈ C) :
    rootCost S C z ≤ pressure S (Step.halfDisk r) 0 := by
  let D := (fun w => rotation a w + z) ⁻¹' C
  have hd : MeasurableSet D :=
    hc.preimage ((rotation a).continuous.measurable.add measurable_const)
  have hr := rootCost_motion (A := D) (B := C) S a z (fun _ => Iff.rfl) 0
  rw [map_zero,zero_add] at hr
  rw [hr,← rootCost_eq_twoSided hs hm he (Step.window_halfDisk r)]
  exact rootCost_antitone hs hm (Step.window_halfDisk r).measurable hd (fun w => ht w) 0

theorem lower_half_abs (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hc : MeasurableSet C) (a : Circle)
    (ht : ∀ w ∈ Step.halfDisk r, rotation a w + z ∈ C)
    (hu : ∀ w ∈ Step.halfDisk r, rotation (-a) w + z ∉ C) :
    |rootCost S C z| ≤ pressure S (Step.halfDisk r) 0 :=
  abs_le.mpr ⟨(abs_le.mp (half_abs hs hm hc a ht hu)).1.trans (pressure_le_inside hs hm he hc z),
    lower_half_le hs hm he hc a ht⟩

theorem Lo_nonneg (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (β x : ℝ) : 0 ≤ Lo S β x :=
  (O_nonneg hs hm β x).trans (pressure_le_inside hs hm he (measurable_sharp β) x)

theorem Lo_half (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hβ : β ∈ Ioc 0 (π/2)) (hr : r ≤ x) :
    |Lo S β x| ≤ pressure S (Step.halfDisk r) 0 := by
  rw [abs_of_nonneg (Lo_nonneg hs hm he β x)]
  apply lower_half_le hs hm he (measurable_sharp β) 1
  rintro w ⟨hw,hw'⟩
  have hi : w.im < 0 := hw'
  rw [mem_ball,dist_zero_right] at hw
  have hx : 0 < w.re+x := by
    linarith only [neg_le_abs w.re,(Complex.abs_re_le_norm w).trans_lt hw,hr]
  have hs' := sin_pos_of_pos_of_lt_pi hβ.1 (hβ.2.trans_lt (half_lt_self pi_pos))
  have hc := cos_nonneg_of_mem_Icc ⟨((neg_lt_zero.mpr pi_div_two_pos).trans hβ.1).le,hβ.2⟩
  simp only [rotation_apply,Circle.coe_one,one_mul,sharp,mem_ofPred_eq,Complex.add_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
  exact ⟨hi,(mul_nonpos_of_nonneg_of_nonpos hc hi.le).trans_lt (mul_pos hs' hx)⟩

theorem integrable_Lo (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hβ : β ∈ Ioc 0 (π/2)) :
    IntegrableOn (Lo S β) (Ioi 0) := by
  have hi := integrable_ray_bound hK (show 0 < (1:ℝ) from one_pos)
  simp only [mul_one] at hi
  refine Integrable.mono' hi (measurable_Lo S β).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact (Lo_half hs hm he hβ (le_refl x)).trans (hh x hx)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
