module

public import UniqueCFT.Model.Report.Null.MarkFactor
public import UniqueCFT.Model.Report.Null.MarkScalar
public import UniqueCFT.Analysis.Rigidity.Profile.Grid

/-! Integration turns the pointwise conditional factorization into
the physical multipoint comparison, using the original field law
and the law of the complete table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open Coupling MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Report Report.Lift Report.Projection
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {R Δ A B : ℝ} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A}
    (hμ : IsSubsequentialScalingLimit ν p m μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    {ι : Type*} {u : ι → Space μ} {C : ι → ℝ} {z : ι → Site} {k : ℕ}

include h hL in
theorem observed_integrable (hb : ∀ j, Essential (u j) (C j)) (z : ι → Site)
    (S : Finset ι) : Integrable (fun x => ∏ j ∈ S, observed μ K u z x j) (table μ hL) := by
  have hm (j : ι) : Measurable (fun x => observed μ K u z x j) :=
    (posterior_measurable h bounded_unit (below_inside μ (u j).property)).comp
      (measurable_table_shift _)
  refine Integrable.of_bound (Finset.measurable_fun_prod S
    (f := fun j x => observed μ K u z x j) fun j _ => hm j).aestronglyMeasurable
    (∏ j ∈ S, C j) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => observed_bound h hL hb z x j

include h in
theorem average_factor (hb : ∀ j, Essential (u j) (C j)) (hp : ∀ j, 0 < C j)
    (hk : 10 ≤ k) (hz : Spaced k z) (S : Finset ι) :
    |(∫ X, ∏ j ∈ S, located hμ u z j X ∂μ.toMeasure) -
        ∫ x, ∏ j ∈ S, observed μ K u z x j ∂table μ hL| ≤
      (S.card : ℝ) * (∏ j ∈ S, C j) *
        (3*Reach.budget (k/2) (box (2*k)) (box (2*k))) := by
  obtain ⟨G,hG⟩ := exists_joined hμ hb z S
  obtain ⟨V,hv,hg⟩ := hG.window
  have h₁ := posterior_integrable h hL hv hg (hG.bound hb)
  have h₂ := observed_integrable h hL hb z S
  rw [←integral_congr_ae (show G =ᵐ[μ.toMeasure] fun X => ∏ j ∈ S, located hμ u z j X from hG),
    ←posterior_expectation h hL hv hg (hG.bound hb),←integral_sub h₁ h₂,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (μ := table μ hL)
    ((S.card : ℝ) * (∏ j ∈ S, C j) *
      (3*Reach.budget (k/2) (box (2*k)) (box (2*k))))) ?_).trans_eq (by simp)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact posterior_factor hμ h hL hb hp hk hz S hG x

open Rigidity.Profile (placeGrid realPoint)

variable [Fintype ι]

def sectionProduct (u : ι → scalarLevel hμ hcf) (z : Rigidity.Profile.Grid (ι × Fin 3)) :=
  ∫ x, ∏ j, (Null.radialSection hμ hcf hL h.realized 3 (u j).val).val
    (Projection.shift (placeGrid z j) x) ∂table μ hL

omit [MeasurableSingletonClass P.menu.A] in
theorem sectionProduct_eq (u : ι → scalarLevel hμ hcf)
    (z : Rigidity.Profile.Grid (ι × Fin 3)) :
    sectionProduct hμ hcf h hL u z =
      ∫ x, ∏ j, observed μ K (fun j => (u j).val.val) (placeGrid z) x j ∂table μ hL := by
  unfold sectionProduct
  exact integral_congr_ae (.of_forall fun x =>
    Finset.prod_congr rfl fun j _ => Null.radialSection_apply hμ hcf hL h.realized 3 (u j).val _)

end UniqueCFT.Radial.Mark
end
