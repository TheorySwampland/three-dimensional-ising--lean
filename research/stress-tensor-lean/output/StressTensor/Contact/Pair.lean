module

public import StressTensor.Contact.Cost
import Mathlib.Tactic.Ring

/-! Estimate each change of a single label. The first-order weight
difference is small without isolating the next label. In the constant
term a nearby second label pays the full volume of a second shell, and a
distant one pays the signed projection estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory UniqueCFT.Mixing UniqueCFT.Report.Response
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Agreement (FiniteSpin)

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {m n t l r : ℕ} {R M a Z : ℝ}
    {c : Control ν ℓ m R M} {A : Tensor} {w : Fin m → Site → ℝ} {G : Fin m → Observable}

theorem diff_local (w : Site → ℝ) {r s t n : ℕ} (hs : r ≤ s) (ht : r ≤ t) :
    SpinLocal (band r n) (fun σ => leg w s n σ - leg w t n σ) :=
  ((leg_local w s n).mono (band_mono hs le_rfl)).sub
    ((leg_local w t n).mono (band_mono ht le_rfl))

theorem pair_predict {T : Finset Site} {F : Observable} {s : ℕ}
    (ν : CriticalState) (ℓ : ℝ × ℝ) (A : Tensor)
    (hT : ∀ x ∈ T, s ≤ latticeRadius x) (hf : SpinLocal T F) :
    (∫ σ, source ℓ A σ * F σ ∂ν.val.toMeasure) =
      ∫ σ, templatePrediction ν ℓ A s σ * F σ ∂ν.val.toMeasure :=
  (prediction_transfer ν ℓ A s hT hf).symm

namespace Sample

variable (h : Sample c a Z n w A)
include h

theorem variation_pair (i : Fin m) (ht : 0 < t) (hu : a*t ≤ 1)
    (hg : Between w n (t/2) t G) (I : Finset (Fin m)) :
    |∫ σ, source ℓ A σ * error (w i) (t/2) t σ * (∏ j ∈ I, G j σ) ∂ν.val.toMeasure| ≤
      c.variationCost * c.step a t := by
  have he := h.error_bound i (t/2) ht
  have hp := h.product_bound hg I (by decide : 0 < 2) (by decide)
  have hS : SpinLocal (band (t/2) t) (error (w i) (t/2) t) := leg_local _ _ _
  have hT := hS.product (hg.product_local I)
  have ho : ∀ x ∈ band (t/2) t ∪ band (t/2) n, t/2 ≤ latticeRadius x := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (band_far _ _ x) (band_far _ _ x)
  simp only [mul_assoc]
  rw [pair_predict ν ℓ A ho hT]
  exact ((c.predict A h.matrix t ht).pair (he.mul_two hp)).trans (h.variation_scale ht hu)

theorem crowded_pair (i j : Fin m) (ht : 0 < t) (hu : a*t ≤ 1) (hr : t/2 ≤ r) (hr' : r ≤ t)
    (hg : Between w n (t/2) (c.b*t) G) (I : Finset (Fin m)) :
    |∫ σ, source ℓ A σ * frozen (w i) (t/2) t σ *
      (leg (w j) r n σ - leg (w j) (c.b*t) n σ) * (∏ p ∈ I, G p σ) ∂ν.val.toMeasure| ≤
      c.crowdedCost * c.step a t := by
  have hw := h.frozen_bound i (t/2) ht (by decide : 0 < 2) (by decide)
  have hd := h.diff_bound j (hr'.trans (c.widen t)) (Nat.mul_pos c.b_pos ht)
    (by decide : 0 < 4) (by decide)
  have hp := h.product_bound hg I (by decide : 0 < 4) (by decide)
  have hS := frozen_local (w i) (t/2) t
  have hT := (diff_local (n := n) (w j) hr (hr.trans (hr'.trans (c.widen t)))).mul
    (hg.product_local I)
  have ho : ∀ x ∈ band (t/2) t ∪ band (t/2) n, t/2 ≤ latticeRadius x := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (band_far _ _ x) (band_far _ _ x)
  simp only [mul_assoc]
  rw [pair_predict ν ℓ A ho (hS.product hT)]
  exact ((c.predict A h.matrix t ht).pair (hw.mul_two (hd.mul_four hp))).trans
    (h.crowded_scale ht hu)

theorem distant_pair (i j : Fin m) (ht : 0 < t) (hl : c.b*t ≤ l) (hn : l < n)
    (hg : Between w n l (2*l) G) (I : Finset (Fin m)) :
    |∫ σ, source ℓ A σ * frozen (w i) (t/2) t σ *
      (leg (w j) l n σ - leg (w j) (2*l) n σ) * (∏ p ∈ I, G p σ) ∂ν.val.toMeasure| ≤
      c.distantCost * c.step a t * (a*l) := by
  have hl' := (ht.trans_le (c.widen t)).trans_le hl
  have hle : l ≤ 2*l := by omega
  have hw := h.frozen_bound i (t/2) ht (by decide : 0 < 1) (by decide)
  have hd := h.diff_bound j hle (hl'.trans_le hle) (by decide : 0 < 1) (by decide)
  have hp := h.product_bound hg I (by decide : 0 < 1) (by decide)
  have hT := (diff_local (n := n) (w j) le_rfl hle).mul (hg.product_local I)
  have he := c.signed t l (t/2) ht (by omega) hl (band (t/2) t) (band l n)
    (band_far _ _) (band_subset _ _) (band_far _ _) _ _ (frozen_local (w i) _ _) hT
    (frozen_cubic _ _ _) (frozen_odd _ _ _) ℓ A
  have hc := c.Cpos
  have hu := arm_pos ν t
  have hv := arm_pos ν l
  have h₁ := (c.predict A h.matrix t ht).abs_mul hw
  have h₂ := hd.abs_mul hp
  have hr := he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity))
    h₂ (size_nonneg _ _) (mul_nonneg (by positivity)
      ((integral_nonneg fun _ => abs_nonneg _).trans h₁))).trans (h.distant_scale ht hl hn))
  simpa only [source, mul_assoc] using hr

end Sample
end StressTensor.Contact
end
