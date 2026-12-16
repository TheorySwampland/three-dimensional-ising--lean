module

public import QFTModel.Ising3D.Definition
import NonzeroQFT.EuclideanLatticeTranslation

/-!
# Translation invariance of all critical spin cylinders

Expand a cylinder indicator in spin monomials on its finite set of labels.
This converts the critical free state's tuple-moment identity into the
probability identity needed by the square-root density matrix.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory QFTModel.Ising3D

variable {α : Type*}

/-- A spin product on an arbitrary finite index set, allowing repeated sites. -/
theorem critical_spin_product_translate (ν : CriticalState) (z : α → Site)
    (t : Finset α) (d : Site) :
    (∫ σ, ∏ i ∈ t, spinValue σ (z i + d) ∂ν.val.toMeasure) =
      ∫ σ, ∏ i ∈ t, spinValue σ (z i) ∂ν.val.toMeasure := by
  classical
  let e := (Fintype.equivFin ↥t).symm
  have he (f : α → ℝ) : (∏ i, f (e i)) = ∏ i ∈ t, f i :=
    (e.prod_comp (fun i => f i.val)).trans (Finset.prod_coe_sort t f)
  simp_rw [← he]
  exact ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.tupleMoment_translate
    ν (fun i => z (e i)) d

theorem integrable_spin_product (ν : ProbabilityMeasure SpinConfiguration)
    (z : α → Site) (t : Finset α) :
    Integrable (fun σ => ∏ i ∈ t, spinValue σ (z i)) ν.toMeasure := by
  have hm (x : Site) : Measurable (fun σ : SpinConfiguration => spinValue σ x) :=
    (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply x)
  have ha (σ : SpinConfiguration) (x : Site) : |spinValue σ x| = 1 := by
    cases h : σ x <;> simp [spinValue, h]
  refine Integrable.of_bound
    (Finset.measurable_prod _ fun i _ => hm (z i)).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun σ => by simp [Real.norm_eq_abs, ha]

variable [Fintype α]

private def signOf (b : Bool) : ℝ := if b then 1 else -1

private theorem cylinder_expansion (ν : ProbabilityMeasure SpinConfiguration)
    (z : α → Site) (x : α → Bool) :
    ν.toMeasure.real {σ | (fun i => σ (z i)) = x} =
      (2 ^ Fintype.card α : ℝ)⁻¹ *
        ∑ t ∈ (Finset.univ : Finset α).powerset, (∏ i ∈ t, signOf (x i)) *
          ∫ σ, ∏ i ∈ t, spinValue σ (z i) ∂ν.toMeasure := by
  classical
  let E : Set SpinConfiguration := {σ | (fun i => σ (z i)) = x}
  have hE : MeasurableSet E := by
    have hm : Measurable (fun σ : SpinConfiguration => fun i => σ (z i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (z i)
    exact hm (measurableSet_singleton x)
  have hpoint (σ : SpinConfiguration) :
      E.indicator (1 : SpinConfiguration → ℝ) σ =
        (2 ^ Fintype.card α : ℝ)⁻¹ *
          ∑ t ∈ (Finset.univ : Finset α).powerset, (∏ i ∈ t, signOf (x i)) *
            ∏ i ∈ t, spinValue σ (z i) := by
    have he (i : α) : signOf (x i) * spinValue σ (z i) + 1 =
        2 * (if σ (z i) = x i then (1 : ℝ) else 0) := by
      cases hx : x i <;> cases hz : σ (z i) <;> norm_num [signOf, spinValue, hx, hz]
    simp_rw [← Finset.prod_mul_distrib, ← Finset.prod_add_one, he]
    rw [Finset.prod_mul_distrib, Finset.prod_boole, Finset.prod_const, Finset.card_univ,
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    simp [E, Set.indicator, funext_iff]
  rw [← integral_indicator_one hE]
  simp_rw [hpoint, integral_const_mul]
  rw [integral_finsetSum _ (fun t _ =>
    (integrable_spin_product ν z t).const_mul (∏ i ∈ t, signOf (x i)))]
  simp_rw [integral_const_mul]

/-- Equality of all finite spin moments gives equality of the full cylinder
law on any finite alphabet, including repeated sites. -/
theorem critical_cylinder_of_moments (ν : CriticalState) (z w : α → Site) (x : α → Bool)
    (h : ∀ t : Finset α, (∫ σ, ∏ i ∈ t, spinValue σ (z i) ∂ν.val.toMeasure) =
      ∫ σ, ∏ i ∈ t, spinValue σ (w i) ∂ν.val.toMeasure) :
    ν.val.toMeasure.real {σ | (fun i => σ (z i)) = x} =
      ν.val.toMeasure.real {σ | (fun i => σ (w i)) = x} := by
  rw [cylinder_expansion ν.val z, cylinder_expansion ν.val w]
  simp_rw [h]

/-- Translation preserves all finite joint spin probabilities, even when
the list of sites has repetitions. -/
theorem critical_cylinder_translate (ν : CriticalState) (z : α → Site) (d : Site)
    (x : α → Bool) :
    ν.val.toMeasure.real {σ | (fun i => σ (z i + d)) = x} =
      ν.val.toMeasure.real {σ | (fun i => σ (z i)) = x} := by
  exact critical_cylinder_of_moments ν _ _ x fun t => critical_spin_product_translate ν z t d

end UniqueCFT
end
