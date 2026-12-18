module

public import StressTensor.Contact.Neutral
import Mathlib.Tactic.Ring

/-! Remove an arbitrary annulus in one step. All the magnetic windows
are signed. The inner radius can be zero, so the last step can span the
entire support of a finite cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory UniqueCFT.Mixing UniqueCFT.Report.Response
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Agreement (FiniteSpin replace_product)

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {m n t s : ℕ} {R M a Z B : ℝ}
    {c : Control ν ℓ m R M} {A : Tensor} {w : Fin m → Site → ℝ} {G : Fin m → Observable}
    {F : Observable} {o : Origin ν}

def NeutralBand (o : Origin ν) (s t : ℕ) (F : Observable) : Prop :=
  ∀ u : Site → ℝ, (∫ σ, F σ * frozen u s t σ ∂ν.val.toMeasure) = 0 ∧
    o.L (fun σ => F σ * frozen u s t σ) = 0

theorem NeutralBand.scale (he : NeutralBand o s t F) (d : ℝ) :
    NeutralBand o s t (fun σ => d * F σ) := by
  intro u
  simpa only [mul_assoc] using neutral_scale (he u) d

def readingCut (ν : CriticalState) (F : Observable) (w : Fin m → Site → ℝ) (n s : ℕ) :=
  ∫ σ, F σ * (∏ i, leg (w i) s n σ) ∂ν.val.toMeasure

namespace Origin

variable (h : Sample (o.attach c) a Z n w A) (hs : s ≤ t) (hF : SpinLocal (box t) F)
    (he : NeutralBand o s t F)
    (hp : Level ν F 1 ((o.attach c).P / (t:ℝ)^3)) (ht : 0 < t) (hu : a*t ≤ 1)
include h hs hF he hp ht hu

theorem label (i : Fin m) (hg : Between w n s t G) (I : Finset (Fin m)) :
    |∫ σ, F σ * (leg (w i) s n σ - leg (w i) t n σ) * (∏ j ∈ I, G j σ)
      ∂ν.val.toMeasure| ≤ (o.attach c).labelCost * (o.attach c).step a t := by
  have htn : t ≤ n := Nat.cast_le.mp ((mul_le_mul_iff_right₀ h.packet.mesh).mp (hu.trans h.lower))
  have hf := (frozen_local (w i) s t).mono (band_subset _ _)
  have hf' := nearest_product hF hf hp
    (h.frozen_bound i s ht (by decide : 0 < 1) (by decide))
    (h.frozen_bound i s ht (by decide : 0 < 2) (by decide)) (he (w i))
  have h₁ := hf'.bound h ht hu hg I
  have h₂ := (hp.pair ((h.error_bound i s ht).mul_two
    (h.product_bound hg I (by decide : 0 < 2) (by decide)))).trans (h.variation_scale ht hu)
  have hfI : FiniteSpin (fun σ => ∏ j ∈ I, G j σ) := ⟨_,hg.product_local I⟩
  have hE : FiniteSpin (fun σ => F σ * error (w i) s t σ) :=
    ⟨_,hF.product (leg_local (fun x => w i x - w i 0) s t)⟩
  have hi := (hf'.finite.mul hfI).integrable ν
  have hj := (hE.mul hfI).integrable ν
  simp only [leg_diff (w i) hs, min_eq_left htn]
  simp only [freeze, mul_add, add_mul]
  rw [integral_add hi hj,Control.labelCost,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ (by simpa only [mul_assoc] using h₂))

theorem increment :
    |readingCut ν F w n s - readingCut ν F w n t| ≤
      (1 + m*(o.attach c).labelCost) * a^3 * (a*t)^o.exponent := by
  have hx : FiniteSpin F := ⟨_,hF⟩
  have hd := (o.attach c).step_pos h.packet.mesh ht
  refine (replace_product ν Finset.univ (X := fun i => leg (w i) s n)
    (Y := fun i => leg (w i) t n) hx (fun i _ => leg_finite _ _ _)
    (fun i _ => leg_finite _ _ _) (fun i _ J hJ =>
      label h hs hF he hp ht hu i (between_two hs hJ) (Finset.univ.erase i))).trans ?_
  rw [Finset.card_univ,Fintype.card_fin,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd.le).trans_eq ?_
  change _ * (a^3 * (a*t)^o.exponent) = _
  ring

omit hp in
theorem increment_bound (hB : 0 < B)
    (hL : Level ν F 1 (B * ((o.attach c).P / (t:ℝ)^3))) :
    |readingCut ν F w n s - readingCut ν F w n t| ≤
      B * ((1 + m*(o.attach c).labelCost) * a^3 * (a*t)^o.exponent) := by
  have hf : SpinLocal (box t) (fun σ => B⁻¹ * F σ) :=
    fun _ _ e => congrArg (B⁻¹ * ·) (hF _ _ e)
  have hh := increment h hs hf (he.scale _) (hL.normalize hB) ht hu
  simp only [readingCut,mul_assoc,integral_const_mul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hB)]
    at hh
  simpa only [readingCut,mul_assoc] using (inv_mul_le_iff₀ hB).mp hh

end Origin
end StressTensor.Contact
end
