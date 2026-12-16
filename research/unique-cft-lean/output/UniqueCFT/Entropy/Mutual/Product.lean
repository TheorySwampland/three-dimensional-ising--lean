module

public import UniqueCFT.Entropy.Mutual.Relative
public import UniqueCFT.Entropy.Mutual.Tensor
import Mathlib.Tactic.Ring

/-! Mutual information is relative entropy against the true product.

Changing to another product reference adds exactly the two marginal
relative entropies. In particular, domination by *any* normalized product
state gives a dimension-independent bound on the mutual information. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder
open SSA Kosaki MeasureTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : Matrix (ι × κ) (ι × κ) ℝ} {τ₁ : Matrix ι ι ℝ} {τ₂ : Matrix κ κ ℝ} {C ε : ℝ}

theorem cross_tensor (D : Resolution ρ) (D₁ : Resolution (traceRight ρ))
    (D₂ : Resolution (traceLeft ρ)) (E : Resolution τ₁) (F : Resolution τ₂)
    (hs : ∀ i j, D.weight (E.tensor F) i j ≠ 0 → 0 < (E.tensor F).val i) :
    cross D (E.tensor F) = cross D₁ E + cross D₂ F := by
  let w (i : ι) (k : κ) := ∑ j, D.weight (E.tensor F) (i, k) j
  have split (i : ι) (k : κ) :
      w i k * Real.log ((E.tensor F).val (i, k)) =
        w i k * Real.log (E.val i) + w i k * Real.log (F.val k) := by
    by_cases hz : w i k = 0
    · simp [hz]
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have h : E.val i * F.val k ≠ 0 := (hs (i, k) j hj).ne'
    obtain ⟨hi, hk⟩ := mul_ne_zero_iff.mp h
    rw [← mul_add, ← Real.log_mul hi hk]
    rfl
  have hr : ∑ i, ∑ k, w i k * Real.log (E.val i) = -cross D₁ E := by
    simp only [← Finset.sum_mul, w, D.sum_weight_right D₁, cross, neg_neg]
  have hl : ∑ i, ∑ k, w i k * Real.log (F.val k) = -cross D₂ F := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, w, D.sum_weight_left D₂, cross, neg_neg]
  rw [cross, Fintype.sum_prod_type]
  change -(∑ i, ∑ k, w i k * Real.log ((E.tensor F).val (i, k))) = _
  simp only [split, Finset.sum_add_distrib, hr, hl, ← neg_add, neg_neg]

theorem relativeEntropy_product_eq (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    (E : Resolution τ₁) (F : Resolution τ₂)
    (hs : ∀ i j, (Resolution.spectral hρ).weight (E.tensor F) i j ≠ 0 →
      0 < (E.tensor F).val i) :
    relativeEntropy ρ (τ₁ ⊗ₖ τ₂) = info ρ +
      relativeEntropy (traceRight ρ) τ₁ + relativeEntropy (traceLeft ρ) τ₂ := by
  let D := Resolution.spectral hρ
  let D₁ := Resolution.spectral (traceRight_posSemidef hρ)
  let D₂ := Resolution.spectral (traceLeft_posSemidef hρ)
  rw [relativeEntropy_eq_cross hρ (E.tensor F) hr hs, cross_tensor D D₁ D₂ E F hs,
    relativeEntropy_eq_cross (traceRight_posSemidef hρ) E ((trace_traceRight ρ).trans hr)
      (D.support_right D₁ E F hs),
    relativeEntropy_eq_cross (traceLeft_posSemidef hρ) F ((trace_traceLeft ρ).trans hr)
      (D.support_left D₂ E F hs), info]
  unfold D₁ D₂
  ring

theorem info_eq_relativeEntropy (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) :
    info ρ = relativeEntropy ρ (product ρ) := by
  let D := Resolution.spectral hρ
  let E := Resolution.spectral (traceRight_posSemidef hρ)
  let F := Resolution.spectral (traceLeft_posSemidef hρ)
  have hs := D.product_support E F
  rw [product, relativeEntropy_eq_cross hρ (E.tensor F) hr hs, cross_tensor D E F E F hs,
    cross_self, cross_self, info]

theorem info_nonneg (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) : 0 ≤ info ρ := by
  rw [info_eq_relativeEntropy hρ hr]
  exact relativeEntropy_nonneg hρ (product_posSemidef hρ) hr (trace_product hr)

theorem integrableOn_product (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) :
    IntegrableOn (fun t => value ρ (product ρ) t - 1 / (1 + t)) (Set.Ioi 0) := by
  let D := Resolution.spectral hρ
  let E := Resolution.spectral (traceRight_posSemidef hρ)
  let F := Resolution.spectral (traceLeft_posSemidef hρ)
  exact Kosaki.integrableOn D (E.tensor F) hr (D.product_support E F)

theorem info_le_relativeEntropy (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    (h₁ : τ₁.PosSemidef) (ht₁ : τ₁.trace = 1) (h₂ : τ₂.PosSemidef) (ht₂ : τ₂.trace = 1)
    (hdom : ρ ≤ C • (τ₁ ⊗ₖ τ₂)) : info ρ ≤ relativeEntropy ρ (τ₁ ⊗ₖ τ₂) := by
  let D := Resolution.spectral hρ
  let E := Resolution.spectral h₁
  let F := Resolution.spectral h₂
  rw [relativeEntropy_product_eq hρ hr E F (weight_support D (E.tensor F) hdom)]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (relativeEntropy_nonneg (traceRight_posSemidef hρ) h₁ ((trace_traceRight ρ).trans hr) ht₁))
    (relativeEntropy_nonneg (traceLeft_posSemidef hρ) h₂ ((trace_traceLeft ρ).trans hr) ht₂)

theorem info_le_log (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    (h₁ : τ₁.PosSemidef) (ht₁ : τ₁.trace = 1) (h₂ : τ₂.PosSemidef) (ht₂ : τ₂.trace = 1)
    (hC : 1 ≤ C) (hdom : ρ ≤ C • (τ₁ ⊗ₖ τ₂)) : info ρ ≤ Real.log C :=
  (info_le_relativeEntropy hρ hr h₁ ht₁ h₂ ht₂ hdom).trans
    (relativeEntropy_le_log hρ (h₁.kronecker h₂) hr (zero_lt_one.trans_le hC) hdom)

theorem info_le_reference (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    (h₁ : τ₁.PosSemidef) (ht₁ : τ₁.trace = 1) (h₂ : τ₂.PosSemidef) (ht₂ : τ₂.trace = 1)
    (hC : 0 ≤ C) (hdom : ρ ≤ C • (τ₁ ⊗ₖ τ₂)) (hε : 0 < ε) (hε' : ε ≤ 1) :
    info ρ ≤ relativeEntropy ρ (reference ρ τ₁ τ₂ ε) :=
  info_le_relativeEntropy hρ hr
    (mix_posSemidef (traceRight_posSemidef hρ) h₁ hε.le hε')
    (trace_mix ((trace_traceRight ρ).trans hr) ht₁)
    (mix_posSemidef (traceLeft_posSemidef hρ) h₂ hε.le hε')
    (trace_mix ((trace_traceLeft ρ).trans hr) ht₂)
    (le_reference hρ h₁ h₂ hC hdom hε hε')

end UniqueCFT.Entropy.Mutual
end
