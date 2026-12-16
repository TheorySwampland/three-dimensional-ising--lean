module

public import UniqueCFT.Entropy.Kosaki.Tail
public import UniqueCFT.Entropy.Kosaki.Passage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar envelopes for regularized relative entropies and the exact
logarithmic cost of multiplying the reference by a positive constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter MeasureTheory

/-- Subtract the trace-one scalar reference from an optimal test value. -/
def integrand (G : ℝ → ℝ) (t : ℝ) := G t - 1 / (1 + t)

/-- The integral of an optimal test value relative to the scalar reference.
All comparisons below require or establish integrability. -/
def entropyIntegral (G : ℝ → ℝ) := ∫ t in Ioi (0 : ℝ), integrand G t

/-- An integrable envelope independent of matrix size. -/
def envelope (K t : ℝ) := if t ≤ 1 then K else 1 / t ^ 2

theorem integrableOn_envelope (K : ℝ) : IntegrableOn (envelope K) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · refine (integrableOn_const (C := K) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun ?_ measurableSet_Ioc
    exact fun t ht => (ite_eq_left ht.2).symm
  · refine (tail_integral one_pos).1.congr_fun ?_ measurableSet_Ioi
    exact fun t ht => (ite_eq_right (not_le.mpr ht)).symm

variable {G : ℝ → ℝ} {K a t : ℝ}

theorem integrand_le_envelope (ht : 0 < t) (hk : G t ≤ K) (hu : G t ≤ 1 / t) :
    integrand G t ≤ envelope K t := by
  unfold envelope integrand
  split
  · exact (sub_le_self _ (by positivity)).trans hk
  · have h : 1 / t - 1 / (1 + t) ≤ 1 / t ^ 2 := by
      field_simp
      linarith
    exact (sub_le_sub hu le_rfl).trans h

/-- Multiplying the reference by a rescales the parameter and adds a
scalar difference of resolvents. -/
def scaledReference (G : ℝ → ℝ) (a t : ℝ) := a⁻¹ * G (t / a)

theorem scaled_integrand (G : ℝ → ℝ) (ha : 0 < a) :
    EqOn (integrand (scaledReference G a))
      (fun t => a⁻¹ * integrand G (t * a⁻¹) + (1 / (a + t) - 1 / (1 + t))) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hc : a⁻¹ * (1 / (1 + t * a⁻¹)) = 1 / (a + t) := by
    field_simp
  simp only [integrand, scaledReference]
  rw [div_eq_mul_inv t, mul_sub, hc]
  ring

theorem scaledReference_integral (hg : IntegrableOn (integrand G) (Ioi 0)) (ha : 0 < a) :
    IntegrableOn (integrand (scaledReference G a)) (Ioi 0) ∧
      entropyIntegral (scaledReference G a) = entropyIntegral G - Real.log a := by
  have hs : IntegrableOn (fun t => integrand G (t * a⁻¹)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_right_iff (integrand G) 0 (inv_pos.mpr ha), zero_mul]
    exact hg
  have hi := hs.const_mul a⁻¹
  constructor
  · rw [integrableOn_congr_fun (scaled_integrand G ha) measurableSet_Ioi]
    exact hi.add (integrableOn_sub ha)
  · unfold entropyIntegral
    rw [setIntegral_congr_fun measurableSet_Ioi (scaled_integrand G ha),
      integral_add hi (integrableOn_sub ha), integral_const_mul, integral_sub ha]
    have he := integral_comp_mul_right_Ioi' (integrand G) 0 (inv_pos.mpr ha)
    rw [zero_mul, smul_eq_mul] at he
    rw [he, sub_eq_add_neg]

end UniqueCFT.Entropy.Kosaki
end
