module

public import UniqueCFT.Lattice.FiniteArm.Loss
public import UniqueCFT.Selection.FiniteArm.Transport

/-!
# Envelope and multiplier bounds for lattice angular transport

The shifted slope used in the derivative estimate pays for the unit
straight arm at the unshifted time. All powers of the physical aperture
are kept outside this comparison.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Loop
open UniqueCFT.Entropy.Sweep
open QFTModel.Ising3D

/-- The straight-length consequence of the first polygon bound. -/
def PolygonMean (ν : CriticalState) (α p γ B : ℝ) : Prop :=
  ∀ v ∈ Ioc (0 : ℝ) 1, ∀ t, armReading ν α v t ≤
    B * v ^ (-γ) * (1 + baseReading ν α p t)

def shiftFactor (α a b : ℝ) := exp (α * max |a| |b|)

def envelopeCost (α a b B : ℝ) := (1 + B) * (1 + 2 * shiftFactor α a b)

variable {p C ε η α a b B D γ : ℝ} {Y : ℝ → ℝ} {m : ℝ → ℂ → ℝ} {e : ℝ}

theorem shiftFactor_pos (α a b : ℝ) : 0 < shiftFactor α a b := exp_pos _

theorem envelopeCost_pos (α a b : ℝ) (hB : 0 ≤ B) : 0 < envelopeCost α a b B := by
  have := shiftFactor_pos α a b
  unfold envelopeCost
  positivity

theorem smooth_measurable (α : ℝ) (hm : Measurable Y) : Measurable (smooth α Y) := by
  have hi : Measurable (fun z : ℝ × ℝ => timeKernel α z.2 * Y (z.1+z.2)) :=
    ((measurable_kernel _).comp measurable_snd).mul (hm.comp (measurable_fst.add measurable_snd))
  exact hi.stronglyMeasurable.integral_prod_right.measurable

theorem shiftFactor.bound {ξ : ℝ} (hξ : ξ ∈ Icc a b) : |ξ| ≤ max |a| |b| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hξ.1),
    hξ.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩

variable (ν : CriticalState)

theorem Horizontal.reading_le_shift (h : Horizontal m e) (hα : 0 < α)
    {ξ : ℝ} (hξ : ξ ∈ Icc a b) (t : ℝ) :
    cutReading ν α m t ≤ shiftFactor α a b * cutReading ν α m (t+ξ) := by
  have hs : |-ξ| ≤ max |a| |b| := (abs_neg ξ).trans_le (shiftFactor.bound hξ)
  have hu := (h.slope_weighted ν hα (t+ξ)).shift_le hα (h.slope_measurable ν)
    (fun s => (h.slope_bounds ν s).1) hs
  rw [add_neg_cancel_right] at hu
  exact hu

theorem PolygonMean.dominates (h : PolygonMean ν α p γ B) (hB : 0 ≤ B)
    (hr : Reserve p C η) (hα : 0 < α) (he : ε ∈ Ioc 0 η)
    (t : ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc a b) :
    1 + armReading ν α 1 t ≤ envelopeCost α a b B *
      (1 + retainedReading ν α p C ε (t+ξ)) := by
  have h₁ := h 1 ⟨zero_lt_one,le_rfl⟩ t
  rw [Real.one_rpow,mul_one] at h₁
  have h₂ : baseReading ν α p t ≤ shiftFactor α a b * (2 * retainedReading ν α p C ε (t+ξ)) :=
    (hr.base.reading_le_shift ν hα hξ t).trans
      (mul_le_mul_of_nonneg_left (hr.base_le ν hα he _) (shiftFactor_pos _ _ _).le)
  have h₃ : 0 ≤ retainedReading ν α p C ε (t+ξ) := (hr.retained he).reading_nonneg ν hα _
  have h₄ := shiftFactor_pos α a b
  unfold envelopeCost
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hB,h₃,
    mul_nonneg hB h₃,h₄,mul_nonneg hB h₄.le,mul_nonneg h₄.le h₃]

theorem Horizontal.paired_integrable (h : Horizontal m e) (hα : 0 < α)
    (hab : a < b) (t : ℝ) {S : ℝ → ℝ → ℝ} (hs : S ε = cutReading ν α m) :
    Integrable (paired S (pairReading ν α) ε t) (labelSquare a b) := by
  have := labelSquare.probability hab
  obtain ⟨K,hK⟩ := plane_smoothed_pair_bound ν hα
  have hm : Measurable (S ε) := hs.symm ▸ smooth_measurable α (h.slope_measurable ν)
  have hx : Measurable (pairReading ν α) :=
    smooth_measurable α (pair_continuous (planeStripEntropy ν)).measurable
  have hd (ξ : ℝ × ℝ → ℝ) (hξ : Measurable ξ) (hi : ∀ᵐ z ∂labelSquare a b, ξ z ∈ Ioo a b) :
      Integrable (fun z => S ε (t+ξ z) - pairReading ν α (t+ξ z)) (labelSquare a b) := by
    have hi' := measurable_const (a := t) |>.add hξ
    refine (integrable_const (shiftFactor α a b * cutReading ν α m t + K)).mono'
      ((hm.comp hi').sub (hx.comp hi')).aestronglyMeasurable ?_
    filter_upwards [hi] with z hz
    have hu := (h.slope_weighted ν hα t).shift_le hα (h.slope_measurable ν)
      (fun s => (h.slope_bounds ν s).1) (shiftFactor.bound (show ξ z ∈ Icc a b from
        ⟨hz.1.le,hz.2.le⟩))
    change ‖S ε (t+ξ z) - pairReading ν α (t+ξ z)‖ ≤ _
    rw [hs, Real.norm_eq_abs,abs_le]
    exact ⟨by
      have hu' : 0 ≤ shiftFactor α a b * cutReading ν α m t :=
        mul_nonneg (shiftFactor_pos _ _ _).le (h.reading_nonneg ν hα _)
      have he : pairReading ν α (t+ξ z) ≤ K := (hK _).2
      linarith only [hu',he,h.reading_nonneg ν hα (t+ξ z)],
      (sub_le_self _ (hK _).1).trans (hu.trans (le_add_of_nonneg_right
        ((hK 0).1.trans (hK 0).2)))⟩
  exact (hd _ measurable_fst ((labelSquare.interior a b).mono fun _ hz => hz.1)).add
    (hd _ measurable_snd ((labelSquare.interior a b).mono fun _ hz => hz.2))

end UniqueCFT.Selection.FiniteArm
end
