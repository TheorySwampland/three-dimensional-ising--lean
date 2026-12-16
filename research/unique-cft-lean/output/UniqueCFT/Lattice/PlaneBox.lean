module

public import UniqueCFT.Lattice.Plane
public import UniqueCFT.Entropy.StateConvergence
import NonzeroQFT.FreeObservable
import NonzeroQFT.FreeState

/-!
# Plane spins of an actual finite free-boundary Gibbs box

The deterministic extension outside the box only makes the sample spaces
common to all radii. All quantum reductions use exactly the sites of the
plane inside the box.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter Entropy QFTModel.Ising3D
open scoped Topology

/-- All sites of the time-zero section of the cubic box. -/
def planeBox (r : ℕ) : Finset PlaneSite :=
  (box r).preimage planeEmbed planeEmbed_injective.injOn

@[simp] theorem mem_planeBox {r : ℕ} {i : PlaneSite} :
    i ∈ planeBox r ↔ planeEmbed i ∈ box r := Finset.mem_preimage

theorem tendsto_planeBox : Tendsto planeBox atTop atTop := by
  refine tendsto_atTop.mpr fun s => ?_
  filter_upwards [ConstructiveQFT.Model.Ising3D.ScalingLimit.eventually_subset_box
    (s.image planeEmbed)] with r hr
  exact fun i hi => mem_planeBox.mpr (hr (Finset.mem_image_of_mem planeEmbed hi))

/-- The plane record of a finite spin configuration. -/
def planeBoxRead {r : ℕ} (σ : BoxConfig r) (i : PlaneSite) : Bool :=
  if h : planeEmbed i ∈ box r then σ ⟨planeEmbed i, h⟩ else false

theorem planeBoxRead_of_mem {r : ℕ} (σ : BoxConfig r) {i : PlaneSite} (hi : i ∈ planeBox r) :
    planeBoxRead σ i = σ ⟨planeEmbed i, mem_planeBox.mp hi⟩ := by
  rw [planeBoxRead, dite_eq_left (mem_planeBox.mp hi)]

/-- The free Gibbs partition function of the comparator's critical box. -/
def freeBoxPartition (r : ℕ) : ℝ := ∑ σ : BoxConfig r, weight criticalBeta .free σ

theorem freeBoxWeight_pos {r : ℕ} (σ : BoxConfig r) : 0 < weight criticalBeta .free σ :=
  Real.exp_pos _

theorem freeBoxPartition_pos (r : ℕ) : 0 < freeBoxPartition r :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The exact probability law of the plane of a finite free box. -/
def planeBoxLaw (r : ℕ) : ProbabilityMeasure (PlaneSite → Bool) :=
  ⟨Measure.sum (fun σ : BoxConfig r =>
    ENNReal.ofReal (weight criticalBeta .free σ / freeBoxPartition r) •
      Measure.dirac (planeBoxRead σ)), by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      div_nonneg (freeBoxWeight_pos _).le (freeBoxPartition_pos r).le), ← Finset.sum_div]
    change ENNReal.ofReal (freeBoxPartition r / freeBoxPartition r) = 1
    rw [div_self (freeBoxPartition_pos r).ne', ENNReal.ofReal_one]⟩

theorem planeBoxLaw_apply (r : ℕ) {E : Set (PlaneSite → Bool)} (hE : MeasurableSet E) :
    (planeBoxLaw r).toMeasure.real E =
      boxExpectation r criticalBeta .free (fun σ => E.indicator 1 (planeBoxRead σ)) := by
  classical
  rw [planeBoxLaw, ProbabilityMeasure.coe_mk, measureReal_def, Measure.sum_apply _ hE,
    tsum_fintype, ENNReal.toReal_sum (by
      intro σ _
      rw [smul_apply, Measure.dirac_apply' _ hE, Set.indicator_apply]
      split <;> simp), boxExpectation, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_apply, Measure.dirac_apply' _ hE, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (freeBoxWeight_pos _).le (freeBoxPartition_pos r).le),
    Set.indicator_apply, Set.indicator_apply]
  split <;> simp [freeBoxPartition]

/-- Convergence of all plane cylinders follows directly from the
free-boundary condition defining the original critical state. -/
theorem planeBoxLaw_converges (ν : CriticalState) :
    CylinderConverges planeBoxLaw atTop (planeLaw ν) := by
  classical
  intro s x
  let j : PlaneSite ↪ Site := ⟨planeEmbed, planeEmbed_injective⟩
  let e := Finset.equivMap j s
  let F : Pattern (s.map j) → ℝ := fun p => if (fun i => p (e i)) = x then 1 else 0
  have ht := ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.tendsto_boxObservable
    ν.property (s.map j) F
  rw [planeLaw_apply ν (measurableSet_cylinder x),
    ← integral_indicator_one ((measurableSet_cylinder x).preimage measurable_planeRead)]
  have he (σ : SpinConfiguration) :
      (planeRead ⁻¹' cylinder x).indicator (1 : SpinConfiguration → ℝ) σ =
        F (fun i => σ i.val) := by
    rw [Set.indicator_apply]
    exact if_congr (by rfl) rfl rfl
  simp_rw [he]
  refine ht.congr' ?_
  filter_upwards [ConstructiveQFT.Model.Ising3D.ScalingLimit.eventually_subset_box (s.map j)]
    with r hr
  rw [planeBoxLaw_apply r (measurableSet_cylinder x)]
  apply congrArg (boxExpectation r criticalBeta .free)
  funext σ
  rw [dite_eq_left hr, Set.indicator_apply]
  have hread : readPattern s (planeBoxRead σ) =
      (fun i => σ ⟨(e i).val, hr (e i).property⟩) := by
    funext i
    exact planeBoxRead_of_mem σ (mem_planeBox.mpr (hr (e i).property))
  unfold F
  exact if_congr (by rw [← hread]; rfl) rfl rfl

end UniqueCFT
end
