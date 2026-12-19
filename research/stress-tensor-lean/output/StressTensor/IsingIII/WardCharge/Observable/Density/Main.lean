module

public import StressTensor.IsingIII.WardCharge.Observable.Density.Approximation

/-! Induction for local integrable observations, using actual functions
as representatives of the approximating magnetic products. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField localField_le measurable_eval)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

/-- A property closed under linear combinations and L¹ limits can be
checked on magnetic products with pairwise disjoint compact supports.
All representatives used in the induction are genuinely local. -/
theorem local_induction_separated (h : IsMagneticCFTLimit ν z μ R Δ) {U : Set (Point 2)}
    (hU : IsOpen U) (P : (TemperedField → ℝ) → Prop)
    (hprod : ∀ (n : ℕ) (f : Fin n → RealTest), IsCompactFamily f →
      (∀ i, tsupport ⇑(f i) ⊆ U) →
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) → P (fun φ => ∏ i, φ (f i)))
    (hzero : P 0)
    (hadd : ∀ F G, Measurable[localField U] F → Measurable[localField U] G →
      Integrable F μ.toMeasure → Integrable G μ.toMeasure → P F → P G → P (F + G))
    (hsmul : ∀ (c : ℝ) F, Measurable[localField U] F → Integrable F μ.toMeasure →
      P F → P (c • F))
    (hlim : ∀ (F : TemperedField → ℝ) (u : ℕ → TemperedField → ℝ),
      Measurable[localField U] F → Integrable F μ.toMeasure →
      (∀ j, Measurable[localField U] (u j)) → (∀ j, Integrable (u j) μ.toMeasure) →
      (∀ j, P (u j)) → Tendsto (fun j => ∫ ω, |u j ω - F ω| ∂μ.toMeasure) atTop (𝓝 0) → P F)
    (F : TemperedField → ℝ) (hF : Measurable[localField U] F)
    (hi : Integrable F μ.toMeasure) : P F := by
  have represent (X : Lp ℝ 2 μ.toMeasure) (hX : X ∈ Submodule.span ℝ (testProducts μ U)) :
      ∃ G : TemperedField → ℝ, Measurable[localField U] G ∧ Integrable G μ.toMeasure ∧
        P G ∧ X =ᵐ[μ.toMeasure] G := by
    induction hX using Submodule.span_induction with
    | mem _ hX =>
      obtain ⟨n, f, hc, hu, hd, hx⟩ := hX
      have hm : Measurable[localField U] (fun φ : TemperedField => ∏ i, φ (f i)) :=
        Finset.measurable_fun_prod _ fun i _ => measurable_eval (hc i) (hu i)
      exact ⟨_, hm, (h.1.2 n f).1, hprod n f hc hu hd, hx⟩
    | zero => exact ⟨0, measurable_const, integrable_zero _ _ _, hzero, Lp.coeFn_zero _ _ _⟩
    | add X Y _ _ ihX ihY =>
      obtain ⟨G, hg, hj, hp, hx⟩ := ihX
      obtain ⟨H, hh, hk, hq, hy⟩ := ihY
      exact ⟨G + H, hg.add hh, hj.add hk, hadd G H hg hh hj hk hp hq,
        (Lp.coeFn_add X Y).trans (hx.add hy)⟩
    | smul c X _ ihX =>
      obtain ⟨G, hg, hj, hp, hx⟩ := ihX
      exact ⟨c • G, hg.const_smul c, hj.const_mul c, hsmul c G hg hj hp,
        (Lp.coeFn_smul c X).trans (hx.const_smul c)⟩
  obtain ⟨u, hu, ht⟩ := approximate_local h hU hF.aestronglyMeasurable hi
  choose g hg hj hp he using fun j => represent (u j) (hu j)
  refine hlim F g hF hi hg hj hp (ht.congr fun j => ?_)
  apply integral_congr_ae
  filter_upwards [he j] with ω hω
  rw [hω]

/-- Local L¹ induction in the prescribed physical law. -/
theorem local_induction (h : IsMagneticCFTLimit ν z μ R Δ) {U : Set (Point 2)}
    (hU : IsOpen U) (P : (TemperedField → ℝ) → Prop)
    (hprod : ∀ (n : ℕ) (f : Fin n → RealTest), IsCompactFamily f →
      (∀ i, tsupport ⇑(f i) ⊆ U) → P (fun φ => ∏ i, φ (f i)))
    (hzero : P 0)
    (hadd : ∀ F G, Measurable[localField U] F → Measurable[localField U] G →
      Integrable F μ.toMeasure → Integrable G μ.toMeasure → P F → P G → P (F + G))
    (hsmul : ∀ (c : ℝ) F, Measurable[localField U] F → Integrable F μ.toMeasure →
      P F → P (c • F))
    (hlim : ∀ (F : TemperedField → ℝ) (u : ℕ → TemperedField → ℝ),
      Measurable[localField U] F → Integrable F μ.toMeasure →
      (∀ j, Measurable[localField U] (u j)) → (∀ j, Integrable (u j) μ.toMeasure) →
      (∀ j, P (u j)) → Tendsto (fun j => ∫ ω, |u j ω - F ω| ∂μ.toMeasure) atTop (𝓝 0) → P F)
    (F : TemperedField → ℝ) (hF : Measurable[localField U] F)
    (hi : Integrable F μ.toMeasure) : P F :=
  local_induction_separated h hU P (fun n f hc hu _ => hprod n f hc hu)
    hzero hadd hsmul hlim F hF hi

end StressTensor.IsingIII.WardCharge.Observable
end
