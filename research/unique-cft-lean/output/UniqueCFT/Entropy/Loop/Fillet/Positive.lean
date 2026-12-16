module

public import UniqueCFT.Entropy.Loop.Fillet.Charge
public import UniqueCFT.Entropy.Loop.ForceSupport
public import UniqueCFT.Entropy.Repair.Motion
import Mathlib.Tactic.Linarith

/-! Reflection about any boundary point sends a convex shoulder into
its complement. This gives the sign of its two-sided pressure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Real TwoSided

variable {S : Finset Site → ℝ} {M s u β η y : ℝ}

theorem left_pressure_nonneg (hs : Submodular S) (hm : SiteBound S M)
    (hb : β ∈ Ioo 0 π) (s y : ℝ) :
    0 ≤ pressure S (left s β) (-point s β y) := by
  let z := -point s β y
  let A := left s β
  let B := {w : ℂ | -w + (z+z) ∈ A}
  have ha : MeasurableSet A := left_measurableSet _ _
  have hm' : MeasurableSet B :=
    ha.preimage (measurable_id'.neg.add_const (z+z))
  have hz : z ∉ A := by
    intro hi
    have hx := hi.2
    simp only [z,point,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,mul_one,add_zero,sub_zero,zero_add,neg_neg,lt_self_iff_false] at hx
  have ht : A ⊆ Bᶜ := by
    intro w hw hw'
    apply hz
    rw [show A = left s β from rfl,mem_left_iff_support _ _ hb]
    intro θ hθ
    have h₁ := (mem_left_iff_support s w hb).mp hw θ hθ
    have h₂ := (mem_left_iff_support s (-w+(z+z)) hb).mp hw' θ hθ
    simp only [support,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have hrot (w : ℂ) : rotation (-1) w = -w := by simp [rotation_apply]
  have he := pressure_motion (A := B) (B := A) S (-1) (z+z)
    (fun w => by rw [hrot]; rfl) z
  rw [hrot,neg_add_cancel_left] at he
  have hi := pressure_antitone hs hm ha hm'.compl ht z
  rw [pressure_compl,←he] at hi
  change 0 ≤ pressure S A z
  linarith only [hi]

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
