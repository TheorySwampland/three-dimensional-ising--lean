module

public import UniqueCFT.Entropy.Loop.ForceSupport
public import UniqueCFT.Entropy.Repair.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reflection in the angular bisector exchanges the two straight
extensions and reverses the circular arc of the isolated shoulder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real Geometry
open scoped ComplexConjugate

def mirrorShift (s β : ℝ) : ℂ := Complex.mk (-s * sin β) (s * cos β - s)

def mirror (s β : ℝ) (z : ℂ) :=
  rotation (-Circle.exp β) (conj z) + mirrorShift s β

variable {s β θ : ℝ} {S : Finset Site → ℝ}

theorem mirror_re (s β : ℝ) (z : ℂ) :
    (mirror s β z).re = -cos β * z.re - sin β * (z.im + s) := by
  rw [mirror,rotation_apply,Circle.coe_neg,Circle.coe_exp,Complex.exp_mul_I,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [mirrorShift, Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem mirror_im (s β : ℝ) (z : ℂ) :
    (mirror s β z).im = cos β * (z.im + s) - sin β * z.re - s := by
  rw [mirror,rotation_apply,Circle.coe_neg,Circle.coe_exp,Complex.exp_mul_I,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [mirrorShift, Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem support_mirror (s β θ : ℝ) (z : ℂ) :
    support s θ (mirror s β z) = support s (β-θ) z := by
  rw [support,support,mirror_re,mirror_im,sin_sub,cos_sub]
  ring

theorem mirror_mem (s : ℝ) (hb : β ∈ Ioo 0 π) (z : ℂ) :
    mirror s β z ∈ left s β ↔ z ∈ left s β := by
  rw [mem_left_iff_support _ _ hb,mem_left_iff_support _ _ hb]
  have hh (θ : ℝ) (hθ : θ ∈ Icc 0 β) : β - θ ∈ Icc 0 β :=
    ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  constructor
  · intro h θ hθ
    have ht := h _ (hh θ hθ)
    rwa [support_mirror,sub_sub_cancel] at ht
  intro h θ hθ
  rw [support_mirror]
  exact h _ (hh θ hθ)

theorem mirror_point (hs : 0 < s) (hb : β < π) (ht : θ ∈ Icc 0 β) :
    mirror s β (-point s β (rise s θ)) = -point s β (rise s (β-θ)) := by
  rw [point_rise hs.le hb ht,point_rise hs.le hb
    (show β-θ ∈ Icc 0 β from ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)]
  apply Complex.ext
  · rw [mirror_re]
    simp only [Complex.neg_re, Complex.neg_im, asComplex,rise,sin_sub]
    ring
  · rw [mirror_im]
    simp only [Complex.neg_re,Complex.neg_im,asComplex,rise,cos_sub]
    ring

theorem mirror_pressure (hf : Inner.FlipInvariant S) (s : ℝ) (hb : β ∈ Ioo 0 π) (z : ℂ) :
    TwoSided.pressure S (left s β) (mirror s β z) = TwoSided.pressure S (left s β) z := by
  let B := (fun w => rotation (-Circle.exp β) w + mirrorShift s β) ⁻¹' left s β
  exact (TwoSided.pressure_motion (A := B) (B := left s β) S (-Circle.exp β)
    (mirrorShift s β) (fun _ => Iff.rfl) (conj z)).trans
      (TwoSided.pressure_reflect hf (mirror_mem s hb) z)

theorem isolated_reflect (hf : Inner.FlipInvariant S) (hs : 0 < s)
    (hb : β ∈ Ioo 0 π) (ht : θ ∈ Icc 0 β) :
    isolated S s β (β-θ) = isolated S s β θ := by
  rw [isolated,isolated,←mirror_point hs hb.2 ht,mirror_pressure hf s hb]

end UniqueCFT.Entropy.Sweep.Shoulder
end
