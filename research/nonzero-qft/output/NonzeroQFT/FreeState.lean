module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Construction of a free-boundary state from convergence of finite spin moments. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped BigOperators Topology

theorem eventually_subset_box (sites : Finset Site) :
    ∀ᶠ r in atTop, sites ⊆ box r := by
  apply (eventually_all_finset sites).mpr
  intro x _
  have h : ∀ᶠ r in atTop, ∀ i : Fin 3, (x i).natAbs ≤ r :=
    eventually_all.mpr fun i => eventually_ge_atTop (x i).natAbs
  filter_upwards [h] with r hr
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  apply abs_le.mp
  rw [← Int.natCast_natAbs]
  exact_mod_cast hr i

/-- Extend a finite configuration by false spins outside the box. -/
def extendBoxConfig {r : ℕ} (σ : BoxConfig r) (x : Site) : Bool :=
  if h : x ∈ box r then σ ⟨x, h⟩ else false

/-- The probability assigned to a spin configuration by the free-box Gibbs law. -/
def freeBoxMass {r : ℕ} (β : ℝ) (σ : BoxConfig r) : ℝ :=
  weight β .free σ / ∑ τ : BoxConfig r, weight β .free τ

private theorem weight_pos {r : ℕ} (β : ℝ) (σ : BoxConfig r) : 0 < weight β .free σ :=
  Real.exp_pos _

/-- The free-box partition function is strictly positive. -/
theorem freeBoxWeight_sum_pos (β : ℝ) (r : ℕ) :
    0 < ∑ σ : BoxConfig r, weight β .free σ :=
  Finset.sum_pos (fun σ _ => weight_pos β σ) Finset.univ_nonempty

theorem freeBoxMass_nonneg (β : ℝ) (r : ℕ) (σ : BoxConfig r) :
    0 ≤ freeBoxMass β σ :=
  div_nonneg (Real.exp_pos _).le (freeBoxWeight_sum_pos β r).le

/-- The finite-volume free Gibbs law embedded into infinite spin configurations. -/
def freeBoxLaw (β : ℝ) (r : ℕ) : ProbabilityMeasure SpinConfiguration := by
  let μ : Measure SpinConfiguration := Measure.sum fun σ : BoxConfig r =>
    ENNReal.ofReal (freeBoxMass β σ) • Measure.dirac (extendBoxConfig σ)
  have hsum : HasSum (fun σ : BoxConfig r => freeBoxMass β σ) 1 := by
    convert hasSum_fintype (fun σ : BoxConfig r => freeBoxMass β σ) using 1
    simp [freeBoxMass, ← Finset.sum_div, (freeBoxWeight_sum_pos β r).ne']
  exact ⟨μ, hsum.isProbabilityMeasure_sum_dirac (freeBoxMass_nonneg β r)⟩

/-- Integration against the embedded free-box law is the normalized finite Gibbs sum. -/
theorem integral_freeBoxLaw (β : ℝ) (r : ℕ) (f : SpinConfiguration → ℂ) :
    (∫ σ, f σ ∂(freeBoxLaw β r).toMeasure) =
      (∑ σ : BoxConfig r, f (extendBoxConfig σ) * (weight β .free σ : ℂ)) /
        ∑ σ : BoxConfig r, (weight β .free σ : ℂ) := by
  change (∫ σ, f σ ∂Measure.sum (fun τ : BoxConfig r =>
    ENNReal.ofReal (freeBoxMass β τ) • Measure.dirac (extendBoxConfig τ))) = _
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  rw [ENNReal.toReal_ofReal (freeBoxMass_nonneg β r σ), Complex.real_smul,
    freeBoxMass, Complex.ofReal_div, Complex.ofReal_sum]
  ring

private def cylinder (sites : Finset Site) (pattern : ↥sites → Bool) :
    Set SpinConfiguration :=
  {σ | ∀ i : ↥sites, σ i.val = pattern i}

private theorem isClopen_cylinder (sites : Finset Site) (pattern : ↥sites → Bool) :
    IsClopen (cylinder sites pattern) := by
  have hset : cylinder sites pattern =
      (fun σ : SpinConfiguration => fun i : ↥sites => σ i.val) ⁻¹' {pattern} := by
    ext σ
    simp [cylinder, funext_iff]
  rw [hset]
  exact (isClopen_discrete _).preimage (continuous_pi fun i => continuous_apply i.val)

private def cylinders : Set (Set SpinConfiguration) :=
  {C | ∃ (sites : Finset Site) (pattern : ↥sites → Bool), C = cylinder sites pattern}

private theorem isPiSystem_cylinders : IsPiSystem cylinders := by
  classical
  rintro _ ⟨s, p, rfl⟩ _ ⟨t, q, rfl⟩ ⟨σ, hσs, hσt⟩
  refine ⟨s ∪ t, fun i => σ i.val, ?_⟩
  ext τ
  constructor
  · rintro ⟨hτs, hτt⟩ i
    rcases Finset.mem_union.mp i.property with hi | hi
    · exact (hτs ⟨i.val, hi⟩).trans (hσs ⟨i.val, hi⟩).symm
    · exact (hτt ⟨i.val, hi⟩).trans (hσt ⟨i.val, hi⟩).symm
  · intro hτ
    exact ⟨fun i => (hτ ⟨i.val, Finset.mem_union_left _ i.property⟩).trans (hσs i),
      fun i => (hτ ⟨i.val, Finset.mem_union_right _ i.property⟩).trans (hσt i)⟩

private theorem generateFrom_cylinders :
    (inferInstance : MeasurableSpace SpinConfiguration) =
      MeasurableSpace.generateFrom cylinders := by
  classical
  apply le_antisymm
  · change MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨x, A, _, rfl⟩
    have hA : Function.eval x ⁻¹' A = ⋃ b : A, {σ : SpinConfiguration | σ x = b.val} := by
      ext σ
      simp
    rw [hA]
    apply MeasurableSet.iUnion
    intro b
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{x}, fun _ => b.val, ?_⟩
    ext σ
    simp [cylinder]
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s, p, rfl⟩
    exact (isClopen_cylinder s p).2.measurableSet

/-- The limiting cylinder probabilities determine the free-boundary spin law uniquely. -/
theorem IsFreeBoundaryState.unique {β : ℝ} {ν η : ProbabilityMeasure SpinConfiguration}
    (hν : IsFreeBoundaryState β ν) (hη : IsFreeBoundaryState β η) : ν = η := by
  apply Subtype.ext
  change ν.toMeasure = η.toMeasure
  have hcover : (⋃ _ : ℕ, (Set.univ : Set SpinConfiguration)) = Set.univ :=
    Set.iUnion_const _
  refine Measure.ext_of_generateFrom_of_iUnion (μ := ν.toMeasure) (ν := η.toMeasure)
    cylinders (fun _ => Set.univ) generateFrom_cylinders isPiSystem_cylinders
    hcover ?_ (fun _ => measure_ne_top _ _) ?_
  · intro _
    exact ⟨∅, fun i => (Finset.notMem_empty i.val i.property).elim, by ext σ; simp [cylinder]⟩
  · rintro _ ⟨s, p, rfl⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν.toMeasure (cylinder s p)),
      ← ENNReal.ofReal_toReal (measure_ne_top η.toMeasure (cylinder s p))]
    exact congrArg ENNReal.ofReal (tendsto_nhds_unique (hν s p) (hη s p))

private theorem freeBoxLaw_cylinder {β : ℝ} {r : ℕ} {sites : Finset Site}
    (pattern : ↥sites → Bool) (hsites : sites ⊆ box r) :
    ((freeBoxLaw β r).toMeasure (cylinder sites pattern)).toReal =
      boxCylinderProbability β r sites pattern := by
  classical
  have hmeas := (isClopen_cylinder sites pattern).2.measurableSet
  change (Measure.sum (fun σ : BoxConfig r =>
    ENNReal.ofReal (freeBoxMass β σ) • Measure.dirac (extendBoxConfig σ))
      (cylinder sites pattern)).toReal = _
  rw [Measure.sum_apply _ hmeas, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas]
  rw [ENNReal.toReal_sum]
  swap
  · intro σ _
    by_cases h : extendBoxConfig σ ∈ cylinder sites pattern <;> simp [Set.indicator, h]
  unfold boxCylinderProbability boxExpectation
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  have hmatch : extendBoxConfig σ ∈ cylinder sites pattern ↔
      ∀ i : ↥sites, ∃ h : i.val ∈ box r, σ ⟨i.val, h⟩ = pattern i := by
    change (∀ i : ↥sites, extendBoxConfig σ i.val = pattern i) ↔ _
    constructor
    · intro h i
      exact ⟨hsites i.property, by simpa [extendBoxConfig, hsites i.property] using h i⟩
    · intro h i
      obtain ⟨hi, hspin⟩ := h i
      simpa [extendBoxConfig, hi] using hspin
  by_cases h : extendBoxConfig σ ∈ cylinder sites pattern
  · simp only [Set.indicator, ite_eq_left h, ite_eq_left (hmatch.mp h), Pi.one_apply, mul_one,
      one_mul]
    exact ENNReal.toReal_ofReal (freeBoxMass_nonneg β r σ)
  · simp only [Set.indicator, ite_eq_right h, ite_eq_right (hmatch.not.mp h), mul_zero,
      ENNReal.toReal_zero, zero_mul, zero_div]

private theorem tendsto_cylinderProbability_of_tendsto_freeBoxLaw
    {β : ℝ} {ν : ProbabilityMeasure SpinConfiguration} {l : Filter ℕ}
    (hl : l ≤ atTop) (hν : Tendsto (freeBoxLaw β) l (𝓝 ν))
    (sites : Finset Site) (pattern : ↥sites → Bool) :
    Tendsto (fun r => boxCylinderProbability β r sites pattern) l
      (𝓝 ((ν.toMeasure (cylinder sites pattern)).toReal)) := by
  let C := cylinder sites pattern
  have hC : IsClopen C := isClopen_cylinder sites pattern
  let f : C(SpinConfiguration, ℝ) :=
    ⟨C.indicator 1, hC.continuous_indicator continuous_const⟩
  have hlimit :=
    (ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp hν
  have hexpect : ∀ η : ProbabilityMeasure SpinConfiguration,
      (∫ σ, f σ ∂η.toMeasure) = (η.toMeasure C).toReal :=
    fun _ => integral_indicator_one hC.2.measurableSet
  simp only [hexpect] at hlimit
  have heq : (fun r => boxCylinderProbability β r sites pattern) =ᶠ[atTop]
      fun r => ((freeBoxLaw β r).toMeasure C).toReal := by
    filter_upwards [eventually_subset_box sites] with r hr
    exact (freeBoxLaw_cylinder pattern hr).symm
  exact hlimit.congr' (heq.filter_mono hl).symm

/-- If every free-box cylinder probability has a limit, all these limits arise from a
single spin law. -/
theorem exists_freeBoundaryState_of_cylinder_tendsto (β : ℝ)
    (h : ∀ (sites : Finset Site) (pattern : ↥sites → Bool),
      ∃ q : ℝ, Tendsto (fun r => boxCylinderProbability β r sites pattern) atTop (𝓝 q)) :
    ∃ ν : ProbabilityMeasure SpinConfiguration, IsFreeBoundaryState β ν := by
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨ν, _, hν⟩ := isCompact_univ.ultrafilter_le_nhds (u.map (freeBoxLaw β)) (by simp)
  refine ⟨ν, ?_⟩
  intro sites pattern
  have hmeasure := tendsto_cylinderProbability_of_tendsto_freeBoxLaw hu hν sites pattern
  obtain ⟨q, hq⟩ := h sites pattern
  have hvalue := tendsto_nhds_unique (hq.mono_left hu) hmeasure
  rwa [hvalue] at hq

/-- Convergence of the free-box cylinder probabilities to a spin law implies weak convergence
of the embedded Gibbs laws to that law. -/
theorem IsFreeBoundaryState.tendsto_freeBoxLaw {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν) :
    Tendsto (freeBoxLaw β) atTop (𝓝 ν) := by
  apply (Filter.tendsto_iff_ultrafilter _ _ _).2
  intro u hu
  obtain ⟨η, _, hη⟩ := isCompact_univ.ultrafilter_le_nhds (u.map (freeBoxLaw β)) (by simp)
  have hηfree : IsFreeBoundaryState β η := by
    intro sites pattern
    have h1 := (hν sites pattern).mono_left hu
    have h2 := tendsto_cylinderProbability_of_tendsto_freeBoxLaw hu hη sites pattern
    exact tendsto_nhds_unique h1 h2 ▸ hν sites pattern
  change Tendsto (freeBoxLaw β) (u : Filter ℕ) (𝓝 η) at hη
  rwa [hηfree.unique hν] at hη

/-- The free-box expectation of the product of spins on a finite set of sites. -/
def boxSpinProductMoment (β : ℝ) (r : ℕ) (sites : Finset Site) : ℝ :=
  boxExpectation r β .free (fun σ => ∏ x ∈ sites, localSpin .free σ x)

/-- The volume monotonicity of finite spin products given by the second Griffiths
inequality for free-boundary boxes with ferromagnetic couplings. -/
def FreeBoxMomentMonotonicity (β : ℝ) : Prop :=
  ∀ (sites : Finset Site) {r R : ℕ}, r ≤ R → sites ⊆ box r →
    boxSpinProductMoment β r sites ≤ boxSpinProductMoment β R sites

private theorem boxSpinProductMoment_le_one (β : ℝ) (r : ℕ) (sites : Finset Site) :
    boxSpinProductMoment β r sites ≤ 1 := by
  apply (div_le_iff₀ (freeBoxWeight_sum_pos β r)).2
  rw [one_mul]
  apply Finset.sum_le_sum
  intro σ _
  have hspin : ∀ x : Site, |localSpin .free σ x| ≤ 1 := by
    intro x
    unfold localSpin
    split
    · split <;> norm_num
    · norm_num
  have hprod : (∏ x ∈ sites, localSpin .free σ x) ≤ 1 :=
    (le_abs_self _).trans (by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun x _ => hspin x))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (weight_pos β σ).le

private theorem boxSpinProductMoment_tendsto_of_monotone {β : ℝ}
    (hmon : FreeBoxMomentMonotonicity β) (sites : Finset Site) :
    ∃ m : ℝ, Tendsto (fun r => boxSpinProductMoment β r sites) atTop (𝓝 m) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_subset_box sites)
  let moments := fun r : ℕ => boxSpinProductMoment β (r + N) sites
  have hmono : Monotone moments := fun r R hrR =>
    hmon sites (Nat.add_le_add_right hrR N) (hN _ (Nat.le_add_left N r))
  have hbdd : BddAbove (Set.range moments) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact boxSpinProductMoment_le_one β (r + N) sites
  exact ⟨_, (tendsto_add_atTop_iff_nat N).1 (tendsto_atTop_ciSup hmono hbdd)⟩

private def patternSign {sites : Finset Site} (pattern : ↥sites → Bool) (x : Site) : ℝ :=
  if h : x ∈ sites then (if pattern ⟨x, h⟩ then 1 else -1) else 0

private theorem patternIndicator_eq_sum {r : ℕ} {sites : Finset Site}
    (pattern : ↥sites → Bool) (hsites : sites ⊆ box r) (σ : BoxConfig r) :
    (if ∀ i : ↥sites, ∃ h : i.val ∈ box r, σ ⟨i.val, h⟩ = pattern i then (1 : ℝ) else 0) =
      (∑ t ∈ sites.powerset, (∏ x ∈ t, patternSign pattern x) *
        (∏ x ∈ t, localSpin .free σ x)) / 2 ^ sites.card := by
  classical
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Finset.prod_one_add, ← Finset.prod_const, ← Finset.prod_div_distrib]
  have hfactor (x : Site) (hx : x ∈ sites) :
      (1 + patternSign pattern x * localSpin .free σ x) / 2 =
        if σ ⟨x, hsites hx⟩ = pattern ⟨x, hx⟩ then 1 else 0 := by
    cases hs : σ ⟨x, hsites hx⟩ <;> cases hp : pattern ⟨x, hx⟩ <;>
      norm_num [patternSign, hx, localSpin, hsites hx, hs, hp]
  split_ifs with h
  · symm
    apply Finset.prod_eq_one
    intro x hx
    obtain ⟨hr, hp⟩ := h ⟨x, hx⟩
    rw [hfactor x hx, ite_eq_left hp]
  · push Not at h
    obtain ⟨⟨x, hx⟩, h⟩ := h
    symm
    apply Finset.prod_eq_zero hx
    rw [hfactor x hx, ite_eq_right (h (hsites hx))]

private theorem boxCylinderProbability_eq_sum {β : ℝ} {r : ℕ} {sites : Finset Site}
    (pattern : ↥sites → Bool) (hsites : sites ⊆ box r) :
    boxCylinderProbability β r sites pattern =
      (∑ t ∈ sites.powerset, (∏ x ∈ t, patternSign pattern x) *
        boxSpinProductMoment β r t) / 2 ^ sites.card := by
  classical
  unfold boxCylinderProbability boxSpinProductMoment boxExpectation
  simp_rw [patternIndicator_eq_sum pattern hsites, div_mul_eq_mul_div,
    ← mul_div_assoc, Finset.sum_mul, ← Finset.sum_div, div_div]
  rw [mul_comm ((2 : ℝ) ^ sites.card), Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- Convergence of all finite spin products suffices for the existence of the
free-boundary state. -/
theorem exists_freeBoundaryState_of_moment_tendsto (β : ℝ)
    (hm : ∀ sites : Finset Site,
      ∃ m : ℝ, Tendsto (fun r => boxSpinProductMoment β r sites) atTop (𝓝 m)) :
    ∃ ν : ProbabilityMeasure SpinConfiguration, IsFreeBoundaryState β ν := by
  classical
  choose limits hlimits using hm
  apply exists_freeBoundaryState_of_cylinder_tendsto
  intro sites pattern
  have hsum := tendsto_finsetSum sites.powerset fun t _ =>
    (hlimits t).const_mul (∏ x ∈ t, patternSign pattern x)
  refine ⟨_, (hsum.div_const ((2 : ℝ) ^ sites.card)).congr' ?_⟩
  filter_upwards [eventually_subset_box sites] with r hr
  exact (boxCylinderProbability_eq_sum pattern hr).symm

/-- Free-box spin-product monotonicity at the critical inverse temperature gives
a critical state. -/
theorem exists_criticalState (hmon : FreeBoxMomentMonotonicity criticalBeta) :
    Nonempty CriticalState := by
  obtain ⟨ν, hν⟩ := exists_freeBoundaryState_of_moment_tendsto criticalBeta
    (boxSpinProductMoment_tendsto_of_monotone hmon)
  exact ⟨⟨ν, hν⟩⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
