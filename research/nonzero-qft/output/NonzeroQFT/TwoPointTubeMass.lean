module

public import NonzeroQFT.RegularityDensity
public import NonzeroQFT.ContactSeparatedKernel
import NonzeroQFT.OSTensorPower
import NonzeroQFT.OSWeightedLimit
import NonzeroQFT.OS
import NonzeroQFT.MomentWeighted
import NonzeroQFT.WickGrowth
import Mathlib.MeasureTheory.Integral.Pi

/-! The inverse-cube bound on the mass of a reflected pair of shrinking insertions. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom Set Metric
open scoped ENNReal NNReal

set_option maxHeartbeats 500000 in
/-- The same inverse-cube bound applies at every short nonzero separation, even
on an axis where a chosen separated representative has not yet been identified. -/
theorem CutoffJointConvergenceAlong.exists_mollifiedPair_inverseCube_bound
    {ν : CriticalState} {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹))
    {μ : FieldLaw} (hM : RepresentsFieldMoments μ M) :
    ∃ C > (0 : ℝ), ∀ x : Point 2, 0 < ‖x‖ → ‖x‖ ≤ 1 →
      ∀ {ε : ℝ} (_hε : 0 < ε), ε ≤ ‖x‖ / 4 →
        ∀ f : Fin 2 → RealTest, (∀ i, IsUnitBumpAt (f i) (![0, x] i) ε) →
          mixedMoment μ f ≤ C / ‖x‖ ^ 3 := by
  obtain ⟨C, hC, hcell⟩ := ν.exists_contactKernel_inverseCube_bound 2
  obtain ⟨ρ, hρ⟩ := hc.exists_jointMeasure ha.1 2
  refine ⟨C * 4 ^ 3, by positivity, fun x hx hx1 ε _hε hsmall f hf => ?_⟩
  let δ := ‖x‖ / 4
  have hδ : 0 < δ := by positivity
  let U : Set (Config 2 2) := {q | ‖q‖ < 2 ∧ δ < dist (q 0) (q 1)}
  have hU : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const ((continuous_apply 0).dist (continuous_apply 1)))
  let K : ℝ≥0 := ⟨C / δ ^ 3, by positivity⟩
  have hdom := hc.restrict_measure_le_of_cellBound hle ha hρ hU K
    (Eventually.of_forall fun j z hz => by
      have hN : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ha.1 j))
      have hbox (i : Fin 2) : z i ∈ box (2 * N j) :=
        mem_box_mul_of_latticePoint_norm_le hN ((norm_le_pi_norm _ i).trans hz.1.le)
      have heq : cutoffSpinCorrelation ν.val selectionProbe (N j : ℝ)⁻¹ z =
          contactKernel ν (N j) (z 0) (z 1) := by
        simp only [cutoffSpinCorrelation, Fin.prod_univ_two, ν.correlate, contactKernel]
      rw [heq, Real.norm_of_nonneg (contactKernel_nonneg _ _ _ _)]
      exact hcell δ hδ (N j) hN (z 0) (hbox 0) (z 1) (hbox 1) hz.2.le)
  let P (z : Config 2 2) : ℝ := ∏ i, f i (z i)
  have hcoord {z : Config 2 2} (hz : z ∈ Function.support P) (i : Fin 2) :
      dist (z i) (![0, x] i) ≤ ε := by
    apply mem_closedBall.mp ((hf i).support ?_)
    exact fun hi => hz (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hsupport : Function.support P ⊆ U := by
    intro z hz
    have hz0 : ‖z 0‖ ≤ ε := by simpa using hcoord hz 0
    have hz1 : dist (z 1) x ≤ ε := by simpa using hcoord hz 1
    have hnorm1 : ‖z 1‖ ≤ ε + ‖x‖ := calc
      ‖z 1‖ = dist (z 1) 0 := (dist_zero_right _).symm
      _ ≤ dist (z 1) x + dist x 0 := dist_triangle _ _ _
      _ ≤ ε + ‖x‖ := by rw [dist_zero_right]; exact add_le_add_left hz1 _
    have hnorm : ‖z‖ < 2 := (pi_norm_lt_iff (by norm_num)).2 (by
      intro i
      fin_cases i
      · exact hz0.trans_lt (by linarith)
      · exact hnorm1.trans_lt (by linarith))
    have hfirst : dist 0 (z 0) ≤ ε := by
      rwa [dist_comm, dist_zero_right]
    have hsecond : dist (z 0) x ≤ dist (z 0) (z 1) + ε :=
      (dist_triangle (z 0) (z 1) x).trans (add_le_add_right hz1 (dist (z 0) (z 1)))
    have hdist : ‖x‖ ≤ ε + dist (z 0) (z 1) + ε := by
      calc
        ‖x‖ = dist 0 x := by simp
        _ ≤ dist 0 (z 0) + dist (z 0) x := dist_triangle _ _ _
        _ ≤ ε + (dist (z 0) (z 1) + ε) := add_le_add hfirst hsecond
        _ = _ := by ring
    exact ⟨hnorm, by dsimp only [δ]; linarith⟩
  have hzero := Function.support_subset_iff'.mp hsupport
  have hcompact : HasCompactSupport P :=
    HasCompactSupport.intro' (isCompact_closedBall (0 : Config 2 2) 2) isClosed_closedBall
      (fun z hz => hzero z (fun hu => hz (mem_closedBall.mpr (by simpa using hu.1.le))))
  have hcont : Continuous P :=
    continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)
  have hint : Integrable P (volume : Measure (Config 2 2)) :=
    hcont.integrable_of_hasCompactSupport hcompact
  have hunit : ∫ z, P z = 1 := by
    unfold P
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [(hf _).mass, Finset.prod_const_one]
  obtain ⟨T, hT⟩ := exists_realTensor 2 f
  have heq : (T : Config 2 2 → ℂ) = fun z => (P z : ℂ) := funext hT
  have hTc : HasCompactSupport (T : Config 2 2 → ℂ) := by
    rw [heq]
    exact hcompact.comp_left Complex.ofReal_zero
  have hval := hM.apply_realTensor hT
  rw [(hρ.2 T hTc).2, heq, integral_complex_ofReal] at hval
  calc
    mixedMoment μ f = ∫ z in U, P z ∂ρ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      exact (Complex.ofReal_injective hval).symm
    _ ≤ ∫ z, P z ∂((K : ℝ≥0∞) • volume.restrict U) :=
      integral_mono_measure hdom (Eventually.of_forall fun z =>
        Finset.prod_nonneg fun i _ => (hf i).nonneg (z i))
        (hint.restrict.smul_measure ENNReal.coe_ne_top)
    _ = C * 4 ^ 3 / ‖x‖ ^ 3 := by
      rw [integral_smul_measure, setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
        hunit, ENNReal.coe_toReal]
      change (K : ℝ) * 1 = _
      rw [mul_one]
      change C / (‖x‖ / 4) ^ 3 = _
      ring

/-- Short-distance mass bound for the actual tangent, before any spectral or
rotation argument. -/
theorem IsProbeTangent.exists_mollifiedPair_inverseCube_bound {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ) :
    ∃ C > (0 : ℝ), ∀ x : Point 2, 0 < ‖x‖ → ‖x‖ ≤ 1 →
      ∀ {ε : ℝ} (_hε : 0 < ε), ε ≤ ‖x‖ / 4 →
        ∀ f : Fin 2 → RealTest, (∀ i, IsUnitBumpAt (f i) (![0, x] i) ε) →
          mixedMoment μ f ≤ C / ‖x‖ ^ 3 := by
  have hpos (j : ℕ) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hpos
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hl
  have hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh ((N j : ℝ)⁻¹) :=
    Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)
  have hc' : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l := hc
  exact hc'.exists_mollifiedPair_inverseCube_bound hle ht.1
    (hc'.representsFieldMoments hle hmag (ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
