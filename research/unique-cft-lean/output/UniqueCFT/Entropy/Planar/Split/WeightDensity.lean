module

public import UniqueCFT.Entropy.Contact.SeamDensity
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional masses of the two separated records

The compression assumption places every conditional mass on F.
The two event inequalities give uniform upper and lower bounds
relative to the unconditioned probability of the cell.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.SplitWeight

open MeasureTheory Filter Set

variable {α : Type*} {E F Z : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {u q : α → ℝ} {l r : ℝ}

structure CellLaw (μ : Measure α) (E F Z : MeasurableSpace α) (q : α → ℝ) (l r : ℝ) : Prop where
  left : E ≤ m₀
  ring : F ≤ Z
  right : Z ≤ m₀
  weight : RecordBound μ m₀ q
  lower : 0 < l
  upper : 0 < r
  visible : ∀ s, MeasurableSet[E] s → AEStronglyMeasurable[F] (μ[s.indicator q | Z]) μ
  bounds : ∀ s, MeasurableSet[E] s →
    ∀ᵐ x ∂μ, l * μ.real s ≤ μ[s.indicator q | Z] x ∧ μ[s.indicator q | Z] x ≤ r * μ.real s

omit [IsProbabilityMeasure μ] in
private theorem trimmed_order (hz : Z ≤ m₀) {f g : α → ℝ}
    (lf : StronglyMeasurable[Z] f) (lg : StronglyMeasurable[Z] g)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ t, MeasurableSet[Z] t → (∫ x in t, f x ∂μ) ≤ ∫ x in t, g x ∂μ) :
    f ≤ᵐ[μ] g := by
  apply ae_of_ae_trim hz
  refine ae_le_of_forall_setIntegral_le (hf.trim hz lf) (hg.trim hz lg) ?_
  intro t ht _
  rw [← setIntegral_trim hz lf ht, ← setIntegral_trim hz lg ht]
  exact h t ht

theorem bounded_cells (he : E ≤ m₀) (hz : Z ≤ m₀)
    (hq : RecordBound μ m₀ q) (s : Set α) (hs : MeasurableSet[E] s)
    (h : ∀ t, MeasurableSet[Z] t →
      l * μ.real s * μ.real t ≤ (∫ x in s ∩ t, q x ∂μ) ∧
      (∫ x in s ∩ t, q x ∂μ) ≤ r * μ.real s * μ.real t) :
    ∀ᵐ x ∂μ, l * μ.real s ≤ μ[s.indicator q | Z] x ∧ μ[s.indicator q | Z] x ≤ r * μ.real s := by
  have hm := he _ hs
  have hi := (hq.integrable le_rfl).indicator hm
  have h₁ : (fun _ => l * μ.real s) ≤ᵐ[μ] μ[s.indicator q | Z] := by
    refine trimmed_order hz stronglyMeasurable_const stronglyMeasurable_condExp
      (integrable_const _) integrable_condExp ?_
    intro t ht
    rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real t),
      setIntegral_condExp hz hi ht, setIntegral_indicator hm, inter_comm]
    exact (h t ht).1
  have h₂ : μ[s.indicator q | Z] ≤ᵐ[μ] (fun _ => r * μ.real s) := by
    refine trimmed_order hz stronglyMeasurable_condExp stronglyMeasurable_const
      integrable_condExp (integrable_const _) ?_
    intro t ht
    rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real t),
      setIntegral_condExp hz hi ht, setIntegral_indicator hm, inter_comm]
    exact (h t ht).2
  exact h₁.and h₂

theorem exists_cell_law (he : E ≤ m₀) (hf : F ≤ Z) (hz : Z ≤ m₀)
    (hu : RecordBound μ m₀ u) (hl : ∃ b : ℝ, 0 < b ∧ ∀ᵐ x ∂μ, b ≤ u x)
    (hc : ∃ C : ℝ, 1 ≤ C ∧ ∀ s t, MeasurableSet[E] s → MeasurableSet[Z] t →
      μ.real s * μ.real t ≤ C * μ.real (s ∩ t) ∧ μ.real (s ∩ t) ≤ C * (μ.real s * μ.real t))
    (h : ∀ f : α → ℝ, RecordBound μ E f → AEStronglyMeasurable[F] (μ[f * (u*u) | Z]) μ) :
    ∃ l r, CellLaw μ E F Z (u*u) l r := by
  obtain ⟨b,hb,hl⟩ := hl
  obtain ⟨C,hC,hc⟩ := hc
  obtain ⟨B,hB⟩ := hu.bound
  have hC' := zero_lt_one.trans_le hC
  let L := |B| + 1
  have hL : 0 < L := by unfold L; positivity
  have hq := hu.mul hu
  refine ⟨b^2 / C, L^2 * C, he, hf, hz, hq, by positivity, by positivity, ?_, ?_⟩
  · intro s hs
    have heq : s.indicator (u*u) = (s.indicator (fun _ => (1 : ℝ))) * (u*u) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [heq]
    exact h _ (RecordBound.indicator_one hs)
  intro s hs
  refine bounded_cells he hz hq s hs ?_
  intro t ht
  have h₁ : (fun _ => b^2) ≤ᵐ[μ] u*u := hl.mono fun x hx =>
    (sq b).trans_le (mul_self_le_mul_self hb.le hx)
  have h₂ : u*u ≤ᵐ[μ] (fun _ => L^2) := by
    filter_upwards [hB] with x hx
    have hle : |u x| ≤ L := hx.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    rw [Pi.mul_apply, ← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have h₃ := (hc s t hs ht).1
  have h₄ := (hc s t hs ht).2
  constructor
  · refine le_trans ?_ (integral_mono_ae (integrable_const _) (hq.integrable le_rfl).integrableOn
      (ae_restrict_of_ae (s := s ∩ t) h₁))
    rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real _), mul_assoc, div_mul_eq_mul_div,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hC').mpr h₃) (sq_nonneg _)
  refine le_trans (integral_mono_ae (hq.integrable le_rfl).integrableOn (integrable_const _)
    (ae_restrict_of_ae (s := s ∩ t) h₂)) ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real _), mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)

end UniqueCFT.Entropy.Planar.SplitWeight
end
