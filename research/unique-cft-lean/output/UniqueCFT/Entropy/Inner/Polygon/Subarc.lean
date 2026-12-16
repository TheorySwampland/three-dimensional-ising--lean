module

public import UniqueCFT.Entropy.Inner.Radial.Symmetry
public import UniqueCFT.Entropy.Inner.Polygon.Arc
public import UniqueCFT.Entropy.Loop.ForceSupport
public import UniqueCFT.Entropy.Repair.Contact
public import UniqueCFT.Geometry.Polygon.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Any subarc of a rounded polygon supplies a containing isolated
shoulder. The pressure comparison is performed at the same physical
root after reflection, rotation and translation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Real Set MeasureTheory Geometry Geometry.Polygon
open scoped ComplexConjugate

variable {S : Finset Site → ℝ} {M r l a θ φ δ : ℝ} {n : ℕ}

/-- In these coordinates the first edge points to the right. -/
def subarcFrame (r δ : ℝ) (z : ℂ) :=
  rotation (-Circle.exp (-δ)) (conj z) + Shoulder.diskCenter r

theorem support_subarc (r δ ψ : ℝ) (z : ℂ) :
    Shoulder.support r ψ (subarcFrame r δ z) = support (ψ+δ) z := by
  rw [Shoulder.support,subarcFrame,rotation_apply,Circle.coe_neg,
    Circle.coe_exp,Complex.exp_mul_I, ← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Shoulder.diskCenter,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,cos_neg,sin_neg,support_apply,sin_add,cos_add]
  ring

theorem point_subarc (hr : 0 < r) (ha : a < π) (hφ : φ ∈ Icc 0 a) (θ : ℝ) :
    subarcFrame r (θ-φ) (capPoint r 0 θ) = -Shoulder.point r a (Shoulder.rise r φ) := by
  rw [Shoulder.point_rise hr.le ha hφ,subarcFrame,rotation_apply,Circle.coe_neg,
    Circle.coe_exp,Complex.exp_mul_I, ← Complex.ofReal_cos,← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [Shoulder.diskCenter,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,cos_neg,sin_neg,capPoint,Shoulder.rise,asComplex,
      sin_sub,cos_sub]
  · linarith only [congrArg (fun x => r * sin φ * x) (sin_sq_add_cos_sq θ)]
  · linarith only [congrArg (fun x => r * cos φ * x) (sin_sq_add_cos_sq θ)]

theorem subarc_containment (ha : a ∈ Ioo 0 π) (hd : 0 ≤ δ) (ht : a+δ ≤ turn n) :
    rounded n l r ⊆ subarcFrame r δ ⁻¹' Shoulder.left r a := by
  intro z hz
  refine (Shoulder.mem_left_iff_support r _ ha).mpr fun ψ hψ => ?_
  rw [support_subarc]
  exact support_rounded ⟨add_nonneg hψ.1 hd,(add_le_add_left hψ.2 δ).trans ht⟩ hz

theorem subarc_pressure (hf : FlipInvariant S) (r δ a : ℝ) (z : ℂ) :
    TwoSided.pressure S (Shoulder.left r a) (subarcFrame r δ z) =
      TwoSided.pressure S (subarcFrame r δ ⁻¹' Shoulder.left r a) z := by
  let B := (fun w => rotation (-Circle.exp (-δ)) w + Shoulder.diskCenter r) ⁻¹'
    Shoulder.left r a
  exact (TwoSided.pressure_motion (A := B) (B := Shoulder.left r a) S (-Circle.exp (-δ))
    (Shoulder.diskCenter r) (fun _ => Iff.rfl) (conj z)).trans
    (TwoSided.pressure_reflect hf (fun _ => Iff.rfl) z)

theorem subarc_bound (h : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hr : 0 < r) (ha : a ∈ Ioo 0 π) (hφ : φ ∈ Icc 0 a)
    (hθ : φ ≤ θ) (ht : a + (θ-φ) ≤ turn n) (l : ℝ) :
    rootMean S r - rootCost S (rounded n l r) (capPoint r 0 θ) ≤
      Shoulder.isolated S r a φ := by
  have hm : Measurable (subarcFrame r (θ-φ)) := by
    unfold subarcFrame
    simp only [rotation_apply]
    fun_prop
  rw [rootCost_eq_twoSided h.submod h.site he (window_rounded _ _ _),
    Shoulder.isolated, ← point_subarc hr ha.2 hφ θ,subarc_pressure hf]
  exact sub_le_sub_left (TwoSided.pressure_antitone h.submod h.site
    (window_rounded _ _ _).measurable ((Shoulder.left_measurableSet r a).preimage hm)
    (subarc_containment ha (sub_nonneg.mpr hθ) ht) _) _

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
