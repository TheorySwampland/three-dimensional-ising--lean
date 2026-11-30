module

public import NonzeroQFT.AtlasBoxEdge
public import NonzeroQFT.SelectionSymmetry

/-! The comparator and Atlas free Gibbs weights, laws, and spin products coincide. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory
open scoped ENNReal

private theorem freeEnergyForward_eq_sum_boxBonds {r : ℕ} (σ : BoxConfig r) :
    freeEnergyForward σ = ∑ b ∈ boxBonds r,
      localSpin .free σ b.1 * localSpin .free σ (boxBondTarget b) := by
  unfold freeEnergyForward boxBonds
  simp only [Finset.mul_sum, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => x.property) ?_ ?_ ?_
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  intro x _
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x.val + Pi.single i (1 : ℤ) ∈ box r
  · simp [boxBondTarget, hx]
  · simp [boxBondTarget, hx, localSpin]

/-- With unit coupling and zero external field the two weights count the same internal edges. -/
theorem weight_free_eq_atlas {r : ℕ} (β : ℝ) (σ : BoxConfig r) :
    weight β .free σ = StatMech.Ising.fvWeight (StatMech.Ising.minusField 3) r
      (StatMech.Ising.bondFinsetInternal 3 r) β 0 (atlasBoxConfigEquiv r σ) := by
  rw [weight_eq_exp_freeEnergyForward, StatMech.Ising.fvWeight, StatMech.Ising.fvEnergy,
    zero_mul, sub_zero, neg_mul_neg, freeEnergyForward_eq_sum_boxBonds,
    atlas_sum_bondFinsetInternal]
  apply congrArg (Real.exp ∘ fun s : ℝ => β * s)
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨hx, hy⟩ := mem_boxBonds.mp hb
  simp only [atlasBoxBond, StatMech.Ising.bond_mk, atlas_spin_glue_eq_localSpin_of_mem σ .free _ hx,
    atlas_spin_glue_eq_localSpin_of_mem σ .free _ hy]

private theorem atlas_glue_minus_eq_extendBoxConfig {r : ℕ} (σ : BoxConfig r) :
    StatMech.Ising.glue (StatMech.Ising.minusField 3) (atlasBoxConfigEquiv r σ) =
      extendBoxConfig σ := by
  funext x
  by_cases hx : x ∈ box r
  · rw [StatMech.Ising.glue_mem _ _ ((atlas_mem_box_iff r x).mpr hx),
      atlasBoxConfigEquiv_apply, extendBoxConfig, dite_eq_left hx]
  · have hxAtlas : x ∉ StatMech.Lattice.box 3 r := fun h => hx ((atlas_mem_box_iff r x).mp h)
    rw [StatMech.Ising.glue_not_mem _ _ hxAtlas, extendBoxConfig, dite_eq_right hx,
      StatMech.Ising.minusField]

/-- The complete finite free laws agree, including their extensions outside the cube. -/
theorem freeBoxLaw_eq_atlas (β : ℝ) (r : ℕ) :
    (freeBoxLaw β r).toMeasure = (StatMech.Ising.freeMeasure 3 r β 0).toMeasure := by
  have hZ : (∑ σ : BoxConfig r, weight β .free σ) =
      StatMech.Ising.fvZ (StatMech.Ising.minusField 3) r
        (StatMech.Ising.bondFinsetInternal 3 r) β 0 := by
    unfold StatMech.Ising.fvZ
    exact Fintype.sum_equiv (atlasBoxConfigEquiv r) _ _ (weight_free_eq_atlas β)
  change Measure.sum (fun σ : BoxConfig r =>
    ENNReal.ofReal (freeBoxMass β σ) • Measure.dirac (extendBoxConfig σ)) =
      StatMech.Ising.fvMeasure (StatMech.Ising.minusField 3) r (StatMech.Ising.bondFinsetInternal 3 r) β 0
  rw [Measure.sum_fintype, StatMech.Ising.fvMeasure]
  apply Fintype.sum_equiv (atlasBoxConfigEquiv r)
  intro σ
  rw [freeBoxMass, hZ, weight_free_eq_atlas, StatMech.Ising.fvProb, atlas_glue_minus_eq_extendBoxConfig]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
