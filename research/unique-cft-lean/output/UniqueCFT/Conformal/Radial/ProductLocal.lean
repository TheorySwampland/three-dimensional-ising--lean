module

public import UniqueCFT.Conformal.Radial.Product

/-! Products of bounded readings have a common square-integrable
representative, local for every region containing the readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ι : Type*}

theorem bounded_product_bound (S : Finset ι) (f : ι → Ambient μ) (C : ι → ℝ)
    (hb : ∀ i, ∀ᵐ X ∂μ.toMeasure, |f i X| ≤ C i) :
    ∀ᵐ X ∂μ.toMeasure, |∏ j ∈ S, f j X| ≤ ∏ j ∈ S, C j := by
  filter_upwards [(eventually_all_finset S).mpr fun j _ => hb j] with X hX
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hX

theorem local_product_measurable (S : Finset ι) (f : ι → Ambient μ) {U : Set (Point 2)}
    (hU : ∀ i ∈ S, f i ∈ localSpace μ U) :
    AEStronglyMeasurable[localField U] (fun X => ∏ i ∈ S, f i X) μ.toMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact aestronglyMeasurable_const
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    have hm : AEStronglyMeasurable[localField U] (f i) μ.toMeasure :=
      mem_lpMeas_iff_aestronglyMeasurable.mp (hU _ (Finset.mem_insert_self _ _))
    exact hm.mul (ih fun _ hj => hU _ (Finset.mem_insert_of_mem hj))

theorem bounded_product (S : Finset ι) (f : ι → Ambient μ)
    (hb : ∀ i, ∃ C : ℝ, ∀ᵐ X ∂μ.toMeasure, |f i X| ≤ C) :
    ∃ G : Ambient μ, G =ᵐ[μ.toMeasure] (fun X => ∏ j ∈ S, f j X) ∧
      ∀ U, (∀ j ∈ S, f j ∈ localSpace μ U) → G ∈ localSpace μ U := by
  choose C hC using hb
  have hp : MemLp (fun X => ∏ j ∈ S, f j X) 2 μ.toMeasure := by
    refine MemLp.of_bound (S.aestronglyMeasurable_fun_prod
      (f := fun i X => f i X) fun j _ => Lp.aestronglyMeasurable (f j)) (∏ j ∈ S, C j) ?_
    simpa only [Real.norm_eq_abs] using bounded_product_bound S f C hC
  refine ⟨_,hp.coeFn_toLp,fun U hU => mem_lpMeas_iff_aestronglyMeasurable.mpr ?_⟩
  apply AEStronglyMeasurable.congr _ hp.coeFn_toLp.symm
  exact local_product_measurable S f hU

end UniqueCFT.Radial
end
