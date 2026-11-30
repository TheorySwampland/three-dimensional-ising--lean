module

public import NonzeroQFT.HankelBump
public import NonzeroQFT.InsertionRowGeometry
public import NonzeroQFT.InsertionRowSmeared
public import NonzeroQFT.InsertionRowSum

/-! Row bounds for the mollified covariances of the actual field in (A33). -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory

private theorem insertionCovarianceEnvelope_threeQuarter_le {r : ℝ} (hr : 0 < r) :
    insertionCovarianceEnvelope ((3 / 4) * r) ≤ 3 * insertionCovarianceEnvelope r := by
  unfold insertionCovarianceEnvelope
  rw [mul_inv_rev, mul_pow]
  norm_num
  linarith only [inv_nonneg.mpr hr.le, inv_nonneg.mpr (pow_nonneg hr.le 3)]

variable {μ : FieldLaw} {M : MomentDistribution} {ρ : Measure (Config 2 2)}
  (hρ : RepresentsJointMeasure M 2 ρ) (hM : RepresentsFieldMoments μ M)
  {A : ℝ} (hA : 0 ≤ A)
  (hdom : ∀ r : ℝ, 0 < r →
    ρ.restrict {z | r < dist (z 0) (z 1)} ≤
      ENNReal.ofReal (A * insertionCovarianceEnvelope r) •
        (volume : Measure (Config 2 2)).restrict {z | r < dist (z 0) (z 1)})

include hρ hM hA hdom

/-- Distinct mollified insertions have the covariance bound at three quarters of
their center spacing. -/
theorem RepresentsJointMeasure.insertionRow_pair_le {m : ℕ} (origin ν : Point 2)
    (hν : ‖ν‖ = 1) {t ε : ℝ} (ht : 0 < t) (hε : ε ≤ t / 8) {f : Fin m → RealTest}
    (hf : ∀ i, IsUnitBumpAt (f i) (insertionRowCenter origin ν t i) ε) {i j : Fin m} (hji : j ≠ i) :
    0 ≤ (∫ ω, ω (f i) * ω (f j) ∂μ.toMeasure) ∧
      (∫ ω, ω (f i) * ω (f j) ∂μ.toMeasure) ≤
        3 * A * insertionCovarianceEnvelope (t * |(j.val : ℝ) - (i.val : ℝ)|) := by
  let d := t * |(j.val : ℝ) - (i.val : ℝ)|
  have hji' : (j.val : ℝ) ≠ (i.val : ℝ) := by
    intro heq
    apply hji
    exact Fin.ext (by exact_mod_cast heq)
  have hd : 0 < d := mul_pos ht (abs_pos.mpr (sub_ne_zero.mpr hji'))
  have hd' : 0 < (3 / 4) * d := mul_pos (by norm_num) hd
  have hp := hρ.integral_mul_le_of_distance_domination hM hA hdom
    (hf i).hasCompactSupport (hf j).hasCompactSupport
    (hf i).nonneg (hf j).nonneg (hf i).mass (hf j).mass hd' (by
      intro x y hx hy
      have hg := insertionRow_gap_le_dist origin ν hν ht.le hε hji.symm
        ((hf i).support hx) ((hf j).support hy)
      rw [insertionRow_natDist_eq_abs_sub] at hg
      simpa only [d, mul_assoc] using hg)
  refine ⟨hp.1, hp.2.trans ?_⟩
  calc
    _ ≤ A * (3 * insertionCovarianceEnvelope d) :=
      mul_le_mul_of_nonneg_left (insertionCovarianceEnvelope_threeQuarter_le hd) hA
    _ = _ := by dsimp only [d]; ring

/-- The finite row bound before estimating the cubic and harmonic sums. -/
theorem RepresentsJointMeasure.insertionRow_covariance_sum_le {m : ℕ} (origin ν : Point 2)
    (hν : ‖ν‖ = 1) {t ε : ℝ} (ht : 0 < t) (hε : ε ≤ t / 8) {f : Fin m → RealTest}
    (hf : ∀ i, IsUnitBumpAt (f i) (insertionRowCenter origin ν t i) ε) (i : Fin m) :
    (∑ j ∈ Finset.univ.erase i, ∫ ω, ω (f i) * ω (f j) ∂μ.toMeasure) ≤
      6 * A * (t⁻¹ ^ 3 * (∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ)⁻¹) ^ 3) +
        t⁻¹ * ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ)⁻¹) := by
  have h := NonzeroQFT.insertion_row_sum_le_series
    (fun i j => ∫ ω, ω (f i) * ω (f j) ∂μ.toMeasure) i (show 0 ≤ 3 * A by positivity) ht
    (fun j hji => (hρ.insertionRow_pair_le hM hA hdom origin ν hν ht hε hf hji).2)
  convert h using 1
  ring

/-- The logarithmic row bound of (A33), with one constant for all lengths,
profiles, chain origins and unit directions at the fixed spacing. -/
theorem RepresentsJointMeasure.exists_insertionRow_covariance_bound {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 1 ≤ B ∧ B ≤ (1 + 36 * A) * (1 + t⁻¹ ^ 3) ∧
      ∀ (N : ℕ) (origin ν : Point 2), ‖ν‖ = 1 → ∀ ε : ℝ, ε ≤ t / 8 →
        ∀ f : Fin (2 * N) → RealTest,
          (∀ i, IsUnitBumpAt (f i) (insertionRowCenter origin ν t i) ε) →
          ∀ i, 1 + (∑ j ∈ Finset.univ.erase i, ∫ ω, ω (f i) * ω (f j) ∂μ.toMeasure) ≤
            B * Real.log (Real.exp 1 + N) := by
  obtain ⟨B, hB, hBt, hrow⟩ := NonzeroQFT.insertion_row_sum_add_one_le
    (show 0 ≤ 3 * A by positivity) ht
  refine ⟨B, hB, hBt.trans_eq ?_, ?_⟩
  · ring
  intro N origin ν hν ε hε f hf i
  exact hrow N (fun i j => ∫ ω, ω (f i) * ω (f j) ∂μ.toMeasure) i
    (fun j hij => (hρ.insertionRow_pair_le hM hA hdom origin ν hν ht hε hf hij).2)

/-- A unit-mass endpoint outside a reflected chain costs only the covariance
at the original time gap `s`. The endpoint support may extend arbitrarily far
in the transverse directions. -/
theorem RepresentsJointMeasure.reflectedInsertionRow_endpoint_pair_le
    (π : Point 2 →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1) (ν : Point 2) (hν : π ν = 1)
    {t ε s : ℝ} (ht : 0 < t) (hε : ε ≤ t / 8) (hs : 0 < s) {m n : ℕ} (i : Fin (m + n))
    {f g : RealTest}
    (hf : IsUnitBumpAt f (insertionRowCenter (((1 / 2 - (m : ℝ)) * t) • ν) ν t i) ε)
    (hgc : HasCompactSupport (g : Point 2 → ℝ)) (hg : ∀ x, 0 ≤ g x) (hgmass : (∫ x, g x) = 1)
    (hside : ∀ x, g x ≠ 0 → π x ≤ -((m : ℝ) * t) - s ∨ (n : ℝ) * t + s ≤ π x) :
    0 ≤ (∫ ω, ω g * ω f ∂μ.toMeasure) ∧
      (∫ ω, ω g * ω f ∂μ.toMeasure) ≤ A * insertionCovarianceEnvelope s := by
  apply hρ.integral_mul_le_of_distance_domination hM hA hdom hgc hf.hasCompactSupport
    hg hf.nonneg hgmass hf.mass hs
  intro x y hx hy
  have hdist := reflectedInsertionRow_endpoint_gap_le_dist π hπ ν hν ht.le i
    (hside x hx) (hf.support hy)
  linarith

omit hρ hM hA hdom

/-- The selected field has the (A33) logarithmic row bound with a single constant
for every spacing, every chain length and all admissible mollifier profiles. -/
theorem CutoffJointConvergenceAlong.exists_insertionRow_covariance_bound {state : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong state.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹)) (hN : Tendsto N atTop atTop)
    (hIR : SelectionSlidingInfrared state) (hrep : RepresentsFieldMoments μ M) :
    ∃ Bstar : ℝ, 1 ≤ Bstar ∧ ∀ t : ℝ, 0 < t →
      ∃ B : ℝ, 1 ≤ B ∧ B ≤ Bstar * (1 + t⁻¹ ^ 3) ∧
        ∀ (m : ℕ) (origin ν : Point 2), ‖ν‖ = 1 → ∀ ε : ℝ, ε ≤ t / 8 →
          ∀ f : Fin (2 * m) → RealTest,
            (∀ i, IsUnitBumpAt (f i) (insertionRowCenter origin ν t i) ε) →
            ∀ i, 1 + (∑ j ∈ Finset.univ.erase i, ∫ ω, ω (f i) * ω (f j) ∂μ.toMeasure) ≤
              B * Real.log (Real.exp 1 + m) := by
  obtain ⟨ρ, hρ⟩ := hc.exists_jointMeasure ha.1 2
  obtain ⟨A, hA, hdom⟩ := hc.exists_twoPoint_measure_le hle ha hN hIR hρ
  exact ⟨1 + 36 * A, le_add_of_nonneg_right (by positivity), fun _ ht =>
    hρ.exists_insertionRow_covariance_bound hrep hA.le hdom ht⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
