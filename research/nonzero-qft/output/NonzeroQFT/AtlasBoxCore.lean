module

public import NonzeroQFT.FreeState
public import Code.Ising.InfiniteVolume

/-! Finite cube and Gibbs reindexing against Atlas commit
`035e1808ca0c8983682b74153a02628d616d77ce`. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory
open scoped ENNReal

/-- Atlas's coordinatewise absolute-value cube is the comparator's cube. -/
theorem atlas_mem_box_iff (r : ℕ) (x : Site) :
    x ∈ StatMech.Lattice.box 3 r ↔ x ∈ box r := by
  simp only [StatMech.Lattice.mem_box, box, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun i => by
    rw [← abs_le, Int.abs_eq_natAbs, Int.ofNat_le]

theorem atlasBoxFinset_eq (r : ℕ) : StatMech.Ising.boxFinset 3 r = box r := by
  ext x
  exact StatMech.Ising.mem_boxFinset.trans (atlas_mem_box_iff r x)

/-- Reindex the finite cube without changing the coordinates of a site. -/
def atlasBoxSiteEquiv (r : ℕ) : (box r : Type) ≃ {x : Site // x ∈ StatMech.Lattice.box 3 r} :=
  Equiv.subtypeEquivRight fun x => (atlas_mem_box_iff r x).symm

/-- The equivalent indexing of the same interior Boolean spin configurations. -/
def atlasBoxConfigEquiv (r : ℕ) : BoxConfig r ≃
    ({x : Site // x ∈ StatMech.Lattice.box 3 r} → Bool) :=
  Equiv.arrowCongr (atlasBoxSiteEquiv r) (Equiv.refl Bool)

@[simp] theorem atlasBoxConfigEquiv_apply {r : ℕ} (σ : BoxConfig r)
    (x : {x : Site // x ∈ StatMech.Lattice.box 3 r}) :
    atlasBoxConfigEquiv r σ x = σ ⟨x.val, (atlas_mem_box_iff r x.val).mp x.property⟩ := rfl

/-- At every interior site the two conventions read the same real spin. -/
theorem atlas_spin_glue_eq_localSpin_of_mem {r : ℕ} (σ : BoxConfig r) (bc : Boundary)
    (η : SpinConfiguration) {x : Site} (hx : x ∈ box r) :
    StatMech.Ising.spin (StatMech.Ising.glue η (atlasBoxConfigEquiv r σ)) x =
      localSpin bc σ x := by
  have hx' := (atlas_mem_box_iff r x).mpr hx
  unfold StatMech.Ising.spin localSpin
  rw [StatMech.Ising.glue_mem η _ hx', atlasBoxConfigEquiv_apply, dite_eq_left hx]

/-- Integrating against Atlas's finite Gibbs law is its normalized finite Gibbs sum. -/
theorem atlas_integral_fvMeasure (r : ℕ) (β h : ℝ) (η : SpinConfiguration)
    (B : Finset (Sym2 Site)) (F : SpinConfiguration → ℝ) :
    (∫ ω, F ω ∂StatMech.Ising.fvMeasure η r B β h) =
      (∑ τ : {x : Site // x ∈ StatMech.Lattice.box 3 r} → Bool,
        F (StatMech.Ising.glue η τ) * StatMech.Ising.fvWeight η r B β h τ) /
          StatMech.Ising.fvZ η r B β h := by
  rw [StatMech.Ising.fvMeasure, ← Measure.sum_fintype,
    integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro τ _
  rw [ENNReal.toReal_ofReal (StatMech.Ising.fvProb_nonneg η r B β h τ),
    StatMech.Ising.fvProb, smul_eq_mul, mul_comm, mul_div_assoc]

/-- Equality of finite weights and observables transfers the exact Gibbs expectation. -/
theorem boxExpectation_eq_atlas_fvMeasure (r : ℕ) (β : ℝ) (bc : Boundary)
    (η : SpinConfiguration) (B : Finset (Sym2 Site))
    (f : BoxConfig r → ℝ) (F : SpinConfiguration → ℝ)
    (hweight : ∀ σ, weight β bc σ = StatMech.Ising.fvWeight η r B β 0 (atlasBoxConfigEquiv r σ))
    (hobs : ∀ σ, f σ = F (StatMech.Ising.glue η (atlasBoxConfigEquiv r σ))) :
    boxExpectation r β bc f = ∫ ω, F ω ∂StatMech.Ising.fvMeasure η r B β 0 := by
  rw [atlas_integral_fvMeasure, boxExpectation, StatMech.Ising.fvZ]
  congr 1
  · exact Fintype.sum_equiv (atlasBoxConfigEquiv r) _ _ (fun σ => by rw [hweight, hobs])
  · exact Fintype.sum_equiv (atlasBoxConfigEquiv r) _ _ hweight

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
