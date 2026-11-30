module

public import NonzeroQFT.GriffithsBox
public import NonzeroQFT.SelectionPairLimit
public import NonzeroQFT.SelectionGrowth

/-! Transfer the Griffiths inequalities from finite boxes to the critical spin correlations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped BigOperators Topology

private theorem mem_box_of_radius_le {x : Site} {r : ℕ} (hr : latticeRadius x ≤ r) :
    x ∈ box r := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)).trans hr

/-- Translating a cube by a lattice site enlarges its radius by at most the maximum coordinate displacement. -/
theorem add_mem_box_of_mem {r : ℕ} {u : Site} (hu : u ∈ box r) (d : Site) :
    u + d ∈ box (r + latticeRadius d) := by
  have hd := mem_box_of_radius_le (x := d) le_rfl
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hu hd ⊢
  intro i
  obtain ⟨hl, hh⟩ := hu i
  obtain ⟨hd₁, hd₂⟩ := hd i
  change _ ≤ u i + d i ∧ u i + d i ≤ _
  omega

private theorem pair_subset_eventually (x y : Site) :
    ∀ᶠ r : ℕ in atTop, ({x,y} : Finset Site) ⊆ box r := by
  filter_upwards [eventually_ge_atTop (latticeRadius x), eventually_ge_atTop (latticeRadius y)]
    with r hx hy
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro (mem_box_of_radius_le hx) (mem_box_of_radius_le hy)

/-- Domain monotonicity for a finite translated box and the convergence of
two-spin observables yield translation invariance in the infinite free state. -/
theorem IsFreeBoundaryState.integral_spin_mul_translate_of_box_shift
    {β : ℝ} {ν : ProbabilityMeasure SpinConfiguration}
    (hpair : ∀ x y : Site,
      Tendsto (fun r => boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ y))
        atTop (𝓝 (∫ σ, spinValue σ x * spinValue σ y ∂ν.toMeasure)))
    (hshift : ∀ {r R : ℕ} (d : Site), (∀ u ∈ box r, u + d ∈ box R) →
      ∀ {sites : Finset Site}, sites ⊆ box r →
      boxSpinProductMoment β r sites ≤ boxSpinProductMoment β R (sites.map (Equiv.addRight d).toEmbedding))
    (x y d : Site) :
    (∫ σ, spinValue σ (x+d) * spinValue σ (y+d) ∂ν.toMeasure) =
      ∫ σ, spinValue σ x * spinValue σ y ∂ν.toMeasure := by
  classical
  by_cases heq : x = y
  · subst y
    have h (u : Site) (σ : SpinConfiguration) : spinValue σ u * spinValue σ u = 1 := by
      cases hu : σ u <;> simp [spinValue, hu]
    simp [h]
  have hle (u v t : Site) (huv : u ≠ v) :
      (∫ σ, spinValue σ u * spinValue σ v ∂ν.toMeasure) ≤
        ∫ σ, spinValue σ (u+t) * spinValue σ (v+t) ∂ν.toMeasure := by
    have hlim := (hpair (u+t) (v+t)).comp (tendsto_add_atTop_nat (latticeRadius t))
    apply le_of_tendsto_of_tendsto (hpair u v) hlim
    filter_upwards [pair_subset_eventually u v] with r hsites
    simpa [Function.comp_def, boxSpinProductMoment, huv, add_right_cancel_iff,
      Equiv.coe_addRight] using
      hshift (r := r) t (fun _ h => add_mem_box_of_mem h t) hsites
  exact le_antisymm (by simpa using hle (x+d) (y+d) (-d) (by simpa using heq)) (hle x y d heq)

/-- Finite-volume Griffiths positivity passes to the thermodynamic two-point function. -/
theorem spinCorrelation_nonneg_of_box {ν : CriticalState}
    (hpair : ∀ x y : Site, Tendsto (fun r => boxExpectation r criticalBeta .free
      (fun σ => localSpin .free σ x * localSpin .free σ y)) atTop
      (𝓝 (∫ σ, spinValue σ x * spinValue σ y ∂ν.val.toMeasure)))
    (hpos : ∀ {r : ℕ} {sites : Finset Site}, sites ⊆ box r →
      0 ≤ boxSpinProductMoment criticalBeta r sites) (x : Site) : 0 ≤ spinCorrelation ν x := by
  by_cases hx : x = 0
  · subst x
    simp
  apply ge_of_tendsto (hpair 0 x)
  filter_upwards [pair_subset_eventually 0 x] with r hr
  simpa [boxSpinProductMoment, Ne.symm hx] using hpos hr

/-- The infinite-volume critical spins have nonnegative two-point functions. -/
theorem CriticalState.spinCorrelation_nonneg (ν : CriticalState) (x : Site) :
    0 ≤ spinCorrelation ν x :=
  spinCorrelation_nonneg_of_box ν.property.tendsto_pair
    (fun hs => boxSpinProductMoment_nonneg criticalBeta_nonneg hs) x

/-- Two-spin expectations in the critical state depend only on the displacement. -/
theorem CriticalState.spinCorrelation_translate (ν : CriticalState) (x h : Site) :
    (∫ σ, spinValue σ x * spinValue σ (x + h) ∂ν.val.toMeasure) = spinCorrelation ν h := by
  simpa only [zero_add, add_comm h x, spinCorrelation] using
    IsFreeBoundaryState.integral_spin_mul_translate_of_box_shift ν.property.tendsto_pair
      (fun d hd _ hs => boxSpinProductMoment_shift_le criticalBeta_nonneg d hd hs) 0 h x

/-- Form of stationarity for a pair specified by its two lattice sites. -/
theorem CriticalState.correlate (ν : CriticalState) (x y : Site) :
    (∫ σ, spinValue σ x * spinValue σ y ∂ν.val.toMeasure) = spinCorrelation ν (y - x) := by
  simpa only [add_sub_cancel] using ν.spinCorrelation_translate x (y - x)

/-- A pointwise box average and critical bubble divergence suffice for selection. -/
theorem SelectionInput.of_boxAverage_bubble {ν : CriticalState} (havg : HasBoxAverageBound ν)
    (hbubble : ¬ Summable (fun x : Site => spinCorrelation ν x ^ 2)) :
    SelectionInput ν :=
  ⟨ν.spinCorrelation_nonneg, ν.spinCorrelation_translate,
    selectionGrowth_of_boxAverage_bubble havg ν.spinCorrelation_nonneg hbubble⟩

/-- Published Messager–Miracle-Solé comparison and the Duminil-Copin–Panis
critical bubble divergence supply all inputs to the susceptibility record argument. -/
theorem SelectionInput.of_mms_bubble {ν : CriticalState} (m : SelectionMMS ν)
    (hbubble : ¬ Summable (fun x : Site => spinCorrelation ν x ^ 2)) :
    SelectionInput ν :=
  .of_boxAverage_bubble (m.boxAverage ν.spinCorrelation_nonneg) hbubble

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
