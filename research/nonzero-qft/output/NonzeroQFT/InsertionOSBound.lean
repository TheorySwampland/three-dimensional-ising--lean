module

public import NonzeroQFT.InsertionBound
public import NonzeroQFT.InsertionOSEndpoint
public import NonzeroQFT.InsertionOSBump
public import NonzeroQFT.RegularityCut
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Covariance of a bounded-mass endpoint envelope with an arbitrary chain smearing. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory Set Filter OsterwalderSchraderAxiom
open scoped ENNReal Topology

/-- The two-point estimate for an endpoint envelope of arbitrary positive mass and a
unit-mass insertion, at positive separation. -/
theorem endpoint_covariance_le {μ : FieldLaw} {M : MomentDistribution} {ρ : Measure (Config 2 2)}
    (hρ : RepresentsJointMeasure M 2 ρ) (hM : RepresentsFieldMoments μ M)
    {A : ℝ} (hA : 0 ≤ A)
    (hdom : ∀ r : ℝ, 0 < r →
      ρ.restrict {z | r < dist (z 0) (z 1)} ≤ ENNReal.ofReal (A * insertionCovarianceEnvelope r) •
        (volume : Measure (Config 2 2)).restrict {z | r < dist (z 0) (z 1)})
    {F g : RealTest} (hc : HasCompactSupport (F : Point 2 → ℝ)) (hF : ∀ x, 0 ≤ F x)
    (hmass : 0 < ∫ x, F x) {c : Point 2} {ε δ : ℝ} (hg : IsUnitBumpAt g c ε)
    (hδ : 0 < δ) (hsep : ∀ x y, F x ≠ 0 → g y ≠ 0 → δ ≤ dist x y) :
    (∫ ω, ω F * ω g ∂μ.toMeasure) ≤ (∫ x, F x) * (A * insertionCovarianceEnvelope δ) := by
  let mass := ∫ x, F x
  let f : RealTest := mass⁻¹ • F
  have hfc : HasCompactSupport (f : Point 2 → ℝ) := hc.smul_left (f := fun _ => mass⁻¹)
  have hfm : (∫ x, f x) = 1 := by
    simp only [f, smul_apply, smul_eq_mul, integral_const_mul]
    exact inv_mul_cancel₀ hmass.ne'
  have hgc : HasCompactSupport (g : Point 2 → ℝ) :=
    (isCompact_closedBall c ε).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hg.support Metric.isClosed_closedBall)
  have h := (hρ.integral_mul_le_of_distance_domination hM hA hdom hfc hgc
    (fun x => mul_nonneg (inv_nonneg.mpr hmass.le) (hF x)) hg.nonneg hfm hg.mass hδ
    (fun x y hx hy => hsep x y (fun he => hx (by simp [f, he])) hy)).2
  simp only [f, map_smul, smul_eq_mul, mul_assoc, integral_const_mul] at h
  exact (inv_mul_le_iff₀' hmass).mp h |>.trans_eq (mul_comm _ _)

/-- Every point of a compact endpoint envelope, shifted by `Nt` or reflected
after that shift, stays at least a quarter-step from all chain smearings. The
original envelope may reach a distance `t/8` into the negative half-space. -/
theorem endpoint_chain_separation (i : Fin 3) {t ε : ℝ} (ht : 0 < t) (hε : ε ≤ t/8)
    {N : ℕ} (j : Fin (2*N)) {F g : RealTest}
    (hF : ∀ x, F x ≠ 0 → -t/8 < x i)
    (hg : IsUnitBumpAt g (insertionRowCenter
      (((1 / 2 - (N : ℝ)) * t) • (Pi.single i 1 : Point 2)) (Pi.single i 1) t j) ε)
    (r : Bool) (x y : Point 2)
    (hx : (if r then (coordinateFieldMirror i).reflectTest (shiftProbe (((N : ℝ)*t) •
      (Pi.single i 1 : Point 2)) F) else shiftProbe (((N : ℝ)*t) • (Pi.single i 1 : Point 2)) F) x ≠ 0)
    (hy : g y ≠ 0) : t / 4 ≤ dist x y := by
  let v : Point 2 := Pi.single i 1
  let origin := (((1/2 - (N : ℝ)) * t) • v)
  let c := insertionRowCenter origin v t j
  have hci : c i = ((j.val : ℝ) + 1/2 - N)*t := by
    simp only [c, insertionRowCenter, origin, v, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one]
    ring
  have hside : x i ≤ -((N : ℝ) * t) + t/8 ∨ (N : ℝ)*t - t/8 ≤ x i := by
    cases r with
    | false =>
      have h := hF _ hx
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h
      exact Or.inr (by linarith)
    | true =>
      have h := hF _ hx
      change -t/8 < (coordinateFieldMirror i).reflect x i - (N : ℝ)*t * (Pi.single i 1 : Point 2) i at h
      rw [coordinateFieldMirror_reflect_apply, ite_eq_left rfl, Pi.single_eq_same, mul_one] at h
      exact Or.inl (by linarith)
  have hj : (j.val : ℝ) + 1 ≤ 2*(N : ℝ) := by exact_mod_cast j.isLt
  have hlow : -((N : ℝ)*t) + t/2 ≤ c i := by
    rw [hci]
    nlinarith [mul_nonneg (Nat.cast_nonneg j.val : (0:ℝ) ≤ j.val) ht.le]
  have hhigh : c i ≤ (N : ℝ)*t - t/2 := by
    rw [hci]
    nlinarith [mul_le_mul_of_nonneg_right hj ht.le]
  have hcy : |y i - c i| ≤ ε :=
    (dist_le_pi_dist y c i).trans (Metric.mem_closedBall.mp (hg.support hy))
  have hxy : |x i - y i| ≤ dist x y := dist_le_pi_dist x y i
  rcases hside with h | h
  · linarith [(abs_le.mp hcy).1, neg_le_abs (x i - y i)]
  · linarith [(abs_le.mp hcy).2, le_abs_self (x i - y i)]

/-- Uniform two-point estimates for the repeated insertions and the compact endpoint
envelopes. The spacing is fixed while the length and smearing radius vary. -/
structure SmearControl (μ : FieldLaw) (i : Fin 3) (t B Q : ℝ) : Prop where
  row (N : ℕ) (ε : ℝ) (hε : ε ≤ t/8) (F : Fin (2*N) → RealTest)
      (hF : ∀ j, IsUnitBumpAt (F j) (insertionRowCenter
        (((1/2 - (N : ℝ))*t) • (Pi.single i 1 : Point 2)) (Pi.single i 1) t j) ε)
      (j : Fin (2*N)) :
    1 + (∑ l ∈ Finset.univ.erase j, ∫ ω, ω (F j) * ω (F l) ∂μ.toMeasure) ≤
      B * Real.log (Real.exp 1 + N)
  edge (N : ℕ) (ε : ℝ) (hε : ε ≤ t/8) (j : Fin (2*N)) (r : Bool) (F g : RealTest)
      (hFc : HasCompactSupport (F : Point 2 → ℝ)) (hF : ∀ x, 0 ≤ F x)
      (hmass : 0 < ∫ x, F x) (hside : ∀ x, F x ≠ 0 → -t/8 < x i)
      (hg : IsUnitBumpAt g (insertionRowCenter
        (((1/2 - (N : ℝ))*t) • (Pi.single i 1 : Point 2)) (Pi.single i 1) t j) ε) :
    (∫ ω, ω (endpointTransform (coordinateFieldMirror i)
      (((N : ℝ)*t) • (Pi.single i 1 : Point 2)) r F) * ω g ∂μ.toMeasure) ≤
      (∫ x, F x) * Q

/-- The selected tangent supplies a common logarithmic row constant at each spacing,
and a finite endpoint cost determined by the covariance at a quarter of that spacing. -/
theorem exists_smearControl {ν : CriticalState} {scale : ℕ → ℕ} {μ : FieldLaw}
    (hm : ProbeMomentsConverge ν.val selectionProbe (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∃ B Q : ℝ,
      1 ≤ B ∧ B ≤ C*(1 + t⁻¹ ^ 3) ∧ 0 ≤ Q ∧ ∀ i : Fin 3, SmearControl μ i t B Q := by
  have ha := isMesh_inverseScale hscale hp
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν scale hp
  obtain ⟨l, hl, hle, M, hM⟩ := exists_ultrafilter_cutoffJointConvergence ha.1 hw
  let : l.NeBot := hl
  have hc : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale scale) M l := hM
  have hrep := hc.representsFieldMoments hle
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ha.1 j)) hm
  obtain ⟨ρ, hρ⟩ := hc.exists_jointMeasure ha.1 2
  obtain ⟨A, hA, hdom⟩ := hc.exists_twoPoint_measure_le hle ha hscale.tendsto_atTop hIR hρ
  refine ⟨1 + 36*A, by positivity, fun t ht => ?_⟩
  obtain ⟨B, hB, hBt, hrows⟩ := hρ.exists_insertionRow_covariance_bound hrep hA.le hdom ht
  refine ⟨B, A*insertionCovarianceEnvelope (t/4), hB, hBt, by
    unfold insertionCovarianceEnvelope; positivity, fun i => ?_⟩
  refine ⟨fun N ε hε F hF j => hrows N _ _ (by rw [Pi.norm_single, norm_one]) ε hε F hF j, ?_⟩
  intro N ε hε j r F g hFc hF hmass hside hg
  let s := ((N : ℝ)*t) • (Pi.single i 1 : Point 2)
  let m := coordinateFieldMirror i
  have hmass' := integral_endpointTransform m s r F
  rw [← hmass']
  apply endpoint_covariance_le hρ hrep hA.le hdom (hasCompactSupport_endpointTransform m s r hFc)
  · cases r <;> exact fun x => hF _
  · exact hmass'.symm ▸ hmass
  · exact hg
  · positivity
  · exact fun x y hx hy => endpoint_chain_separation i ht hε j hside hg r x y hx hy

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
