module

public import UniqueCFT.Conformal.Domain.Conditional
public import UniqueCFT.Lattice.Observation.CellGibbs
public import UniqueCFT.Lattice.ExternalField.Separated

/-! The two-slice conditional estimate on the actual finite Ising
measure. It uses uniform spatial mixing on two arbitrary records.
The receiving record can occupy an entire separated plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter Set Mixing Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open scoped ENNReal Classical

variable {V X : Type*} [Fintype V] [MeasurableSpace X]
variable {J : V → V → ℝ} {g : V → ℝ} {S T : Finset V}
variable {p : (V → Bool) → X} {F : (V → Bool) → ℝ} {C B : ℝ}

/-- An event of a receiving record is an admissible local spin test. -/
theorem gibbs_conditionalSecond (hc : CrossRatioBound (blockWeight J g S T) C)
    (hC : 1 ≤ C) (hf : SpinLocal S F)
    (hp : ∀ σ τ, (∀ v ∈ T, σ v = τ v) → p σ = p τ)
    (hB : C * DSS.average J g (fun σ => F σ ^ 2) ≤ B^2) :
    ConditionalSecond (gibbsLaw J g) p F B := by
  have hm : Measurable p := measurable_of_countable p
  apply conditionalSecond_of_sets hm
  intro s hs
  let G := (p ⁻¹' s).indicator (fun _ => (1 : ℝ))
  have hg : SpinLocal T G := by
    intro σ τ he
    simp only [G, Set.indicator, mem_preimage, hp σ τ he]
  have hF : SpinLocal S (fun σ => F σ ^ 2) := fun σ τ h => congrArg (· ^ 2) (hf σ τ h)
  have hG : ∀ σ, 0 ≤ G σ := fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h := average_mul_le_of_crossRatio hc hC hF hg (fun _ => sq_nonneg _) hG
  have h' := h.trans (mul_le_mul_of_nonneg_right hB
    (show 0 ≤ DSS.average J g G by rw [← integral_gibbsLaw]; exact integral_nonneg hG))
  rw [← integral_gibbsLaw, ← integral_gibbsLaw] at h'
  have he : (fun σ => F σ ^ 2 * G σ) = (p ⁻¹' s).indicator (fun σ => F σ ^ 2) := by
    funext σ
    simp only [G, Set.indicator]
    split <;> simp
  unfold G at h'
  rw [he, integral_indicator (hm hs), integral_indicator (hm hs),
    setIntegral_const, smul_eq_mul, mul_one] at h'
  have hi : IntegrableOn (fun σ => F σ ^ 2) (p ⁻¹' s) (gibbsLaw J g) := Integrable.of_finite
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal h').trans_eq ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Arbitrary fixed diameter-to-gap ratio. The distance is measured in
lattice units before sending the mesh to zero. -/
theorem exists_conditionalSecond (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (D : Finset Site) (o : Site) (r : ℕ), b ≤ r →
      ∀ S T : Finset ↥D, (∀ i ∈ S, latticeRadius (i.val - o) ≤ k * r) →
        (∀ i ∈ S, ∀ j ∈ T, r ≤ latticeRadius (j.val - i.val)) →
        ∀ (g : ↥D → ℝ) (F : (↥D → Bool) → ℝ) (p : (↥D → Bool) → X),
        SpinLocal S F → (∀ σ τ, (∀ v ∈ T, σ v = τ v) → p σ = p τ) →
        ∀ B : ℝ, C * DSS.average (IsingI.Harnack.coupling (graph D)) g (fun σ => F σ ^ 2) ≤ B^2 →
          ConditionalSecond (gibbsLaw (IsingI.Harnack.coupling (graph D)) g) p F B := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_separated_crossRatio ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro D o r hr S T hs ht g F p hf hp B hB
  exact gibbs_conditionalSecond (h D o r hr S T hs ht g) hC hf hp hB

end UniqueCFT.Diamond.Domain
end
