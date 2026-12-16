module

public import UniqueCFT.Entropy.Loop.Corner.Rigid
import Mathlib.Tactic.Linarith

/-! Comparison with the two half disks at a straight boundary point.
The sharp region is contained in the lower half-plane and contains
the whole lower half disk up to the vertex of the corner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open MeasureTheory Set TwoSided Real Metric

variable {S : Finset Site → ℝ} {M β x r : ℝ} {C : Set ℂ} {z : ℂ}

theorem measurable_sharp (β : ℝ) : MeasurableSet (sharp β) :=
  measurable_flat.inter (measurableSet_lt (measurable_const.mul Complex.measurable_im)
    (measurable_const.mul Complex.measurable_re))

theorem measurable_elbow (β : ℝ) : MeasurableSet (elbow β) :=
  (measurableSet_lt measurable_const Complex.measurable_re).inter
    (measurableSet_lt (measurable_const.mul Complex.measurable_im)
      (measurable_const.mul Complex.measurable_re))

theorem measurable_O (S : Finset Site → ℝ) (β : ℝ) : Measurable (O S β) :=
  measurable_pressure S (K := fun _ : ℝ => sharp β)
    (measurable_snd (measurable_sharp β)) Complex.measurable_ofReal

theorem half_le (hs : Submodular S) (hm : SiteBound S M)
    (hc : MeasurableSet C) (a : Circle)
    (ht : ∀ w ∈ Step.halfDisk r, rotation a w + z ∈ C) :
    pressure S C z ≤ pressure S (Step.halfDisk r) 0 := by
  let D := (fun w => rotation a w + z) ⁻¹' C
  have hd : MeasurableSet D :=
    hc.preimage ((rotation a).continuous.measurable.add measurable_const)
  have hr := pressure_motion (A := D) (B := C) S a z (fun _ => Iff.rfl) 0
  rw [map_zero,zero_add] at hr
  rw [hr]
  exact pressure_antitone hs hm (Step.window_halfDisk r).measurable hd (fun w => ht w) 0

theorem half_abs (hs : Submodular S) (hm : SiteBound S M)
    (hc : MeasurableSet C) (a : Circle)
    (ht : ∀ w ∈ Step.halfDisk r, rotation a w + z ∈ C)
    (hu : ∀ w ∈ Step.halfDisk r, rotation (-a) w + z ∉ C) :
    |pressure S C z| ≤ pressure S (Step.halfDisk r) 0 := by
  have h := half_le hs hm hc.compl (-a) hu
  rw [pressure_compl] at h
  exact abs_le.mpr ⟨neg_le.mp h,half_le hs hm hc a ht⟩

theorem O_half (hs : Submodular S) (hm : SiteBound S M)
    (hβ : β ∈ Ioo 0 (π/2)) (hr : r ≤ x) :
    |O S β x| ≤ pressure S (Step.halfDisk r) 0 := by
  apply half_abs hs hm (measurable_sharp β) 1
  · rintro w ⟨hw,hw'⟩
    have hi : w.im < 0 := hw'
    rw [mem_ball,dist_zero_right] at hw
    have hx : 0 < w.re+x := by
      linarith only [neg_le_abs w.re,(Complex.abs_re_le_norm w).trans_lt hw,hr]
    have hs' := sin_pos_of_pos_of_lt_pi hβ.1 (hβ.2.trans (half_lt_self pi_pos))
    have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hβ.1,hβ.2⟩
    simp only [rotation_apply,Circle.coe_one,one_mul,sharp,mem_ofPred_eq,Complex.add_re,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
    exact ⟨hi,(mul_neg_of_pos_of_neg hc hi).trans (mul_pos hs' hx)⟩
  rintro w ⟨_,hw⟩ hu
  have hi : w.im < 0 := hw
  have ht := hu.1
  simp only [rotation_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul,Complex.add_im,
    Complex.neg_im,Complex.ofReal_im,add_zero] at ht
  linarith only [hi,ht]

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
