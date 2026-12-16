module

public import UniqueCFT.Lattice.Mixing.Test
public import NonzeroQFT.FreeObservable
public import NonzeroQFT.SelectionSymmetry
public import NonGaussianQFT.Grid.Limit
public import IsingI.Harnack.Graph
public import Mathlib.MeasureTheory.Function.L2Space

/-! Transfer finite spin estimates to the genuine free-boundary
thermodynamic state, with arbitrary real cylinder readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Filter MeasureTheory IsingI.Harnack
open scoped Topology

/-- The directed coupling array counts each interior edge once. -/
theorem mass_box_free (N : ℕ) (σ : BoxConfig N) :
    DSS.mass (coupling (graph (box N))) 0 σ = weight criticalBeta .free σ := by
  rw [mass_coupling, weight_eq_exp_freeEnergyForward]
  simp only [FiniteSpin.boltzmann, FiniteSpin.edgeExponents, FiniteSpin.monomial_add,
    RandomCurrent.monomial_single, coupling_eq]
  apply congrArg Real.exp
  let term (e : BoxBond) :=
    criticalBeta * (localSpin .free σ e.1 * localSpin .free σ (boxBondTarget e))
  calc
    _ = ∑ e ∈ bonds (box N), term e := by
      rw [← Finset.sum_coe_sort (bonds (box N)) term]
      refine Finset.sum_congr rfl fun e _ => ?_
      obtain ⟨hl, hr⟩ := mem_bonds.mp e.property
      simp only [term, localSpin, dite_eq_left hl, dite_eq_left hr]
      rfl
    _ = _ := by
      simp only [bonds, Finset.sum_filter, Finset.sum_product, freeEnergyForward, term,
        Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun x _ => x.val) (fun x _ => x.property)
        (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩) ?_
      intro x _
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hx : x.val + Pi.single j 1 ∈ box N
      · simp only [boxBondTarget, hx, ↓reduceIte]
      · simp [boxBondTarget, hx, localSpin]

private theorem average_from_mass {V : Type} [Fintype V] (J : V → V → ℝ)
    (w F : (V → Bool) → ℝ) (hw : ∀ σ, DSS.mass J 0 σ = w σ)
    (s : Finset (V → Bool)) (hs : ∀ σ, σ ∈ s) :
    DSS.average J 0 F = (∑ σ ∈ s, F σ * w σ) / (∑ σ ∈ s, w σ) := by
  classical
  have he : s = Finset.univ := Finset.eq_univ_of_forall hs
  simp only [DSS.average, DSS.part, hw, he]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

theorem average_eq_boxExpectation (N : ℕ) (F : BoxConfig N → ℝ) :
    DSS.average (coupling (graph (box N))) 0 F = boxExpectation N criticalBeta .free F := by
  exact average_from_mass (coupling (graph (box N))) (weight criticalBeta .free) F
    (mass_box_free N) Finset.univ Finset.mem_univ

variable {S T : Finset Site} {F H : SpinConfiguration → ℝ}

/-- Every real finite-site spin reading is integrable. -/
theorem SpinLocal.integrable (hF : SpinLocal S F) (ν : ProbabilityMeasure SpinConfiguration) :
    Integrable F ν.toMeasure := by
  obtain ⟨f, rfl⟩ := hF.exists_test
  exact integrable_spinCylinderObservable ν S f

theorem SpinLocal.memLp_two (hF : SpinLocal S F) (ν : ProbabilityMeasure SpinConfiguration) :
    MemLp F 2 ν.toMeasure := by
  apply (memLp_two_iff_integrable_sq (hF.integrable ν).aestronglyMeasurable).mpr
  simpa only [sq] using (hF.mul hF).integrable ν

/-- Free-box expectations converge for arbitrary real local observables.
Values outside the current box can be filled arbitrarily after the box
contains the fixed support. -/
theorem tendsto_box_average (ν : CriticalState) (hF : SpinLocal S F) :
    Tendsto (fun N => DSS.average (coupling (graph (box N))) 0
      (fun σ => F (extendSpin (box N) σ))) atTop (𝓝 (∫ σ, F σ ∂ν.val.toMeasure)) := by
  obtain ⟨f, rfl⟩ := hF.exists_test
  refine (ν.property.tendsto_boxObservable S f).congr' ?_
  filter_upwards [eventually_subset_box S] with N hN
  rw [average_eq_boxExpectation]
  apply congrArg (boxExpectation N criticalBeta .free)
  funext σ
  rw [dite_eq_left hN]
  apply congrArg f
  funext i
  simp only [extendSpin, dite_eq_left (hN i.property)]

/-- Multiplying and taking absolute values commute with restriction
to a free box. The supports need not be disjoint. -/
theorem tendsto_box_pair (ν : CriticalState) (hF : SpinLocal S F) (hH : SpinLocal T H) :
    Tendsto (fun N => DSS.average (coupling (graph (box N))) 0
      (fun σ => F (extendSpin (box N) σ) * H (extendSpin (box N) σ)))
      atTop (𝓝 (∫ σ, F σ * H σ ∂ν.val.toMeasure)) :=
  tendsto_box_average ν (S := S ∪ T) (F := fun σ => F σ * H σ)
    ((hF.mono Finset.subset_union_left).mul (hH.mono Finset.subset_union_right))

end UniqueCFT.Mixing
end
