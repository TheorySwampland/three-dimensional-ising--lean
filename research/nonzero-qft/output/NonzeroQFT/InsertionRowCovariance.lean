module

public import NonzeroQFT.JointMeasureDensityUnique
public import NonzeroQFT.InsertionRowLattice
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The selected two-point covariance has the two distance powers used in (A33). -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

/-- A common upper envelope for the short- and long-distance covariance powers. -/
def insertionCovarianceEnvelope (r : ℝ) : ℝ := r⁻¹ ^ 3 + r⁻¹

theorem insertionCovarianceEnvelope_antitone {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    insertionCovarianceEnvelope r ≤ insertionCovarianceEnvelope s := by
  have hi := inv_anti₀ hs hsr
  exact add_le_add (pow_le_pow_left₀ (inv_nonneg.mpr (hs.trans_le hsr).le) hi 3) hi

theorem insertionCovarianceEnvelope_continuousAt {r : ℝ} (hr : r ≠ 0) :
    ContinuousAt insertionCovarianceEnvelope r := by
  have hinv : ContinuousAt (fun u : ℝ => u⁻¹) r := continuousAt_id.inv₀ hr
  exact (hinv.pow 3).add hinv

private theorem injective_finTwo_of_dist_pos {x : Config 2 2}
    (hx : 0 < dist (x 0) (x 1)) : Function.Injective x := by
  intro i j hij
  have hneq := dist_pos.mp hx
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hneq hij).elim
  · exact (hneq hij.symm).elim
  · rfl

private theorem cutoffSpinCorrelation_two_eq_contactKernel (ν : CriticalState) (N : ℕ)
    (z : Fin 2 → Site) :
    cutoffSpinCorrelation ν.val selectionProbe (N : ℝ)⁻¹ z = contactKernel ν N (z 0) (z 1) := by
  simp only [cutoffSpinCorrelation, Fin.prod_univ_two, ν.correlate, contactKernel]

private theorem CutoffJointConvergenceAlong.twoPoint_measure_le_of_eventually_cellBound
    {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹))
    {ρ : Measure (Config 2 2)} (hρ : RepresentsJointMeasure M 2 ρ) {A : ℝ} (hA : 0 ≤ A)
    (hcell : ∀ᶠ j in atTop, ∀ u v : Site,
      let d := dist (latticePoint (N j : ℝ)⁻¹ u) (latticePoint (N j : ℝ)⁻¹ v)
      0 < d → contactKernel ν (N j) u v ≤ A * insertionCovarianceEnvelope d * ((N j : ℝ)⁻¹)^6)
    {r : ℝ} (hr : 0 < r) :
    ρ.restrict {z | r < dist (z 0) (z 1)} ≤
      ENNReal.ofReal (A * insertionCovarianceEnvelope r) •
        volume.restrict {z | r < dist (z 0) (z 1)} := by
  let U : Set (Config 2 2) := {y | r < dist (y 0) (y 1)}
  have hU : IsOpen U := isOpen_lt continuous_const ((continuous_apply 0).dist (continuous_apply 1))
  let C : ℝ≥0 := ⟨A * insertionCovarianceEnvelope r, by
    unfold insertionCovarianceEnvelope
    positivity⟩
  have hdom := hc.restrict_measure_le_of_cellBound hle ha hρ hU C (by
    filter_upwards [hcell] with j hj
    intro z hz
    have hdist : r < dist (latticePoint (N j : ℝ)⁻¹ (z 0)) (latticePoint (N j : ℝ)⁻¹ (z 1)) := hz
    rw [cutoffSpinCorrelation_two_eq_contactKernel,
      Real.norm_of_nonneg (contactKernel_nonneg _ _ _ _)]
    refine (hj _ _ (hr.trans hdist)).trans ?_
    change A * insertionCovarianceEnvelope _ * ((N j : ℝ)⁻¹)^6 ≤
      (A * insertionCovarianceEnvelope r) * ((N j : ℝ)⁻¹)^(3 * 2)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (insertionCovarianceEnvelope_antitone hr hdist.le) hA) (by positivity))
  change ρ.restrict U ≤ ENNReal.ofReal (C : ℝ) • volume.restrict U
  rwa [ENNReal.ofReal_coe_nnreal]

/-- The selected two-point measure is dominated locally by the lattice envelope. -/
theorem CutoffJointConvergenceAlong.twoPoint_measure_le_of_cellBound {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹)) (hN : Tendsto N atTop atTop)
    {ρ : Measure (Config 2 2)} (hρ : RepresentsJointMeasure M 2 ρ) {A : ℝ} (hA : 0 ≤ A)
    (hcell : ∀ n : ℕ, 32 ≤ n → ∀ u v : Site,
      0 < dist (latticePoint (n : ℝ)⁻¹ u) (latticePoint (n : ℝ)⁻¹ v) →
      contactKernel ν n u v ≤
        A * insertionCovarianceEnvelope (dist (latticePoint (n : ℝ)⁻¹ u)
          (latticePoint (n : ℝ)⁻¹ v)) * ((n : ℝ)⁻¹)^6)
    {r : ℝ} (hr : 0 < r) :
    ρ.restrict {z | r < dist (z 0) (z 1)} ≤
      ENNReal.ofReal (A * insertionCovarianceEnvelope r) •
        volume.restrict {z | r < dist (z 0) (z 1)} :=
  hc.twoPoint_measure_le_of_eventually_cellBound hle ha hρ hA
    ((hN.eventually_ge_atTop 32).mono fun j hj => hcell (N j) hj) hr

/-- Uniform measure domination from pointwise decay along the selected scales. -/
theorem CutoffJointConvergenceAlong.exists_twoPoint_measure_le_of_pointwiseDecay
    {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹)) (hN : Tendsto N atTop atTop)
    (hIR : SelectedPointwiseDecay ν N)
    {ρ : Measure (Config 2 2)} (hρ : RepresentsJointMeasure M 2 ρ) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r →
      ρ.restrict {z | r < dist (z 0) (z 1)} ≤
        ENNReal.ofReal (A * insertionCovarianceEnvelope r) •
          volume.restrict {z | r < dist (z 0) (z 1)} := by
  obtain ⟨A, hA, hcell⟩ := ν.exists_contactKernel_global_bound_of_pointwiseDecay hN hIR
  exact ⟨A, hA, fun _ hr => hc.twoPoint_measure_le_of_eventually_cellBound hle ha hρ hA.le hcell hr⟩

/-- Uniform measure domination in probe units, using the selected lattice covariance. -/
theorem CutoffJointConvergenceAlong.exists_twoPoint_measure_le {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹)) (hN : Tendsto N atTop atTop)
    (hIR : SelectionSlidingInfrared ν)
    {ρ : Measure (Config 2 2)} (hρ : RepresentsJointMeasure M 2 ρ) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r →
      ρ.restrict {z | r < dist (z 0) (z 1)} ≤
        ENNReal.ofReal (A * insertionCovarianceEnvelope r) •
          volume.restrict {z | r < dist (z 0) (z 1)} :=
  hc.exists_twoPoint_measure_le_of_pointwiseDecay hle ha hN
    (hIR.selectedPointwiseDecay ν.boxAverageBound hN) hρ

private theorem CutoffJointConvergenceAlong.twoPoint_envelope_of_eventually_cellBound
    {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹))
    {H : CorrelationKernel} (hH : HasSeparatedMomentDensity M H) {A : ℝ} (hA : 0 ≤ A)
    (hcell : ∀ᶠ j in atTop, ∀ u v : Site,
      let d := dist (latticePoint (N j : ℝ)⁻¹ u) (latticePoint (N j : ℝ)⁻¹ v)
      0 < d → contactKernel ν (N j) u v ≤ A * insertionCovarianceEnvelope d * ((N j : ℝ)⁻¹)^6) :
    ∀ x : Config 2 2, 0 < dist (x 0) (x 1) →
      0 ≤ H 2 x ∧ H 2 x ≤ A * insertionCovarianceEnvelope (dist (x 0) (x 1)) := by
  obtain ⟨ρ, hρ⟩ := hc.exists_jointMeasure ha.1 2
  let : ρ.Regular := hρ.1
  have hac : ρ.restrict {x | Function.Injective x} ≪ volume :=
    absolutelyContinuous_injective_of_separated_le ρ (hc.measure_le_on_separated_region hle ha hρ)
  have hcont := (hH 2 (by decide) (by decide)).1
  have hrep : H 2 =ᵐ[volume] separatedJointDensity ρ := by
    apply ae_eq_of_represents_separatedMoments (hH 2 (by decide) (by decide)).2
    intro f hf hdis
    obtain ⟨hi, heq⟩ := hρ.2 f hf
    obtain ⟨hint, hval⟩ := integral_separatedJointDensity hac f hi hdis
    exact ⟨hint, heq.trans hval⟩
  have hnonneg : ∀ᵐ x ∂(volume : Measure (Config 2 2)), 0 ≤ H 2 x :=
    hrep.mono (fun x hx => hx ▸ separatedJointDensity_nonneg ρ x)
  have hnonneg_point : Set.EqOn (fun x => max (H 2 x) 0) (H 2)
      {x | Function.Injective x} :=
    eqOn_injective_config_of_ae_eq (hcont.sup continuousOn_const) hcont
      (ae_restrict_of_ae (hnonneg.mono fun _ hx => max_eq_left hx))
  have hlocal (r : ℝ) (hr : 0 < r) (x : Config 2 2) (hx : r < dist (x 0) (x 1)) :
      H 2 x ≤ A * insertionCovarianceEnvelope r := by
    let U : Set (Config 2 2) := {y | r < dist (y 0) (y 1)}
    have hU : IsOpen U := isOpen_lt continuous_const ((continuous_apply 0).dist (continuous_apply 1))
    have hUi : U ⊆ {x | Function.Injective x} :=
      fun _ hy => injective_finTwo_of_dist_pos (hr.trans hy)
    let C : ℝ≥0 := ⟨A * insertionCovarianceEnvelope r, by
      unfold insertionCovarianceEnvelope
      positivity⟩
    have hdom' := hc.twoPoint_measure_le_of_eventually_cellBound hle ha hρ hA hcell hr
    have hdom : ρ.restrict U ≤ (C : ℝ≥0∞) • volume.restrict U := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact hdom'
    have hbound : ∀ᵐ y ∂(volume : Measure (Config 2 2)).restrict U, H 2 y ≤ C := by
      filter_upwards [ae_separatedJointDensity_le_of_restrict_le hU.measurableSet C hdom,
        ae_restrict_of_ae (s := U) hrep] with y hy hy' using hy' ▸ hy
    have hcU := hcont.mono hUi
    have hEq := Measure.eqOn_open_of_ae_eq (hbound.mono (fun _ hy => min_eq_left hy)) hU
      (hcU.inf continuousOn_const) hcU
    exact min_eq_left_iff.mp (hEq hx)
  intro x hx
  refine ⟨max_eq_left_iff.mp (hnonneg_point (injective_finTwo_of_dist_pos hx)), ?_⟩
  let d := dist (x 0) (x 1)
  have : (𝓝[<] d).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx⟩
  have hlimit : ContinuousAt (fun r => A * insertionCovarianceEnvelope r) d :=
    continuousAt_const.mul (insertionCovarianceEnvelope_continuousAt hx.ne')
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds hlimit.tendsto (s := Iio d))
  have hpos : ∀ᶠ r : ℝ in 𝓝 d, 0 < r := Ioi_mem_nhds hx
  filter_upwards [self_mem_nhdsWithin (s := Iio d) (a := d),
    hpos.filter_mono nhdsWithin_le_nhds] with r hrd hr
  exact hlocal r hr x hrd

/-- The two-site lattice envelope passes to the continuous two-point density of the same
joint limit, with the same constant, at every pair of distinct points. -/
theorem CutoffJointConvergenceAlong.twoPoint_envelope_of_cellBound {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹)) (hN : Tendsto N atTop atTop)
    {H : CorrelationKernel} (hH : HasSeparatedMomentDensity M H) {A : ℝ} (hA : 0 ≤ A)
    (hcell : ∀ n : ℕ, 32 ≤ n → ∀ u v : Site,
      0 < dist (latticePoint (n : ℝ)⁻¹ u) (latticePoint (n : ℝ)⁻¹ v) →
      contactKernel ν n u v ≤
        A * insertionCovarianceEnvelope (dist (latticePoint (n : ℝ)⁻¹ u)
          (latticePoint (n : ℝ)⁻¹ v)) * ((n : ℝ)⁻¹)^6) :
    ∀ x : Config 2 2, 0 < dist (x 0) (x 1) →
      0 ≤ H 2 x ∧ H 2 x ≤ A * insertionCovarianceEnvelope (dist (x 0) (x 1)) :=
  hc.twoPoint_envelope_of_eventually_cellBound hle ha hH hA
    ((hN.eventually_ge_atTop 32).mono fun j hj => hcell (N j) hj)

/-- Pointwise lattice decay along the selected scales bounds the separated two-point density. -/
theorem CutoffJointConvergenceAlong.exists_twoPoint_envelope_of_pointwiseDecay
    {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹)) (hN : Tendsto N atTop atTop)
    (hIR : SelectedPointwiseDecay ν N) {H : CorrelationKernel} (hH : HasSeparatedMomentDensity M H) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : Config 2 2, 0 < dist (x 0) (x 1) →
      0 ≤ H 2 x ∧ H 2 x ≤ A * insertionCovarianceEnvelope (dist (x 0) (x 1)) := by
  obtain ⟨A, hA, hcell⟩ := ν.exists_contactKernel_global_bound_of_pointwiseDecay hN hIR
  exact ⟨A, hA, hc.twoPoint_envelope_of_eventually_cellBound hle ha hH hA.le hcell⟩

/-- The continuous separated two-point density obeys the covariance envelope of (A2) in probe units. -/
theorem CutoffJointConvergenceAlong.exists_twoPoint_envelope {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹)) (hN : Tendsto N atTop atTop)
    (hIR : SelectionSlidingInfrared ν) {H : CorrelationKernel} (hH : HasSeparatedMomentDensity M H) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : Config 2 2, 0 < dist (x 0) (x 1) →
      0 ≤ H 2 x ∧ H 2 x ≤ A * insertionCovarianceEnvelope (dist (x 0) (x 1)) :=
  hc.exists_twoPoint_envelope_of_pointwiseDecay hle ha hN
    (hIR.selectedPointwiseDecay ν.boxAverageBound hN) hH

end ConstructiveQFT.Model.Ising3D.ScalingLimit
