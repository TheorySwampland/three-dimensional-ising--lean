module

public import NonzeroQFT.AtlasBoxFree
public import Code.Ising.GKS

/-! Agreement of the finite free correlation functions. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- Every finite spin product supported inside the cube has identical free expectations. -/
theorem boxSpinProductMoment_eq_atlas (β : ℝ) (r : ℕ) (A : Finset Site) (hA : A ⊆ box r) :
    boxSpinProductMoment β r A =
      ∫ ω, StatMech.Ising.spinProd A ω ∂(StatMech.Ising.freeMeasure 3 r β 0).toMeasure := by
  change boxExpectation r β .free (fun σ => ∏ x ∈ A, localSpin .free σ x) =
    ∫ ω, StatMech.Ising.spinProd A ω ∂StatMech.Ising.fvMeasure (StatMech.Ising.minusField 3)
      r (StatMech.Ising.bondFinsetInternal 3 r) β 0
  apply boxExpectation_eq_atlas_fvMeasure _ _ _ _ _ _ _ (weight_free_eq_atlas β)
  intro σ
  unfold StatMech.Ising.spinProd
  exact Finset.prod_congr rfl fun x hx =>
    (atlas_spin_glue_eq_localSpin_of_mem σ .free _ (hA hx)).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
