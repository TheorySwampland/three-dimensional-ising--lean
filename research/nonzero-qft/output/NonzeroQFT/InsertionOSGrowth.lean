module

public import NonzeroQFT.InsertionOS
public import NonzeroQFT.InsertionOSBound
import NonzeroQFT.InsertionEndpointGeometry
import NonzeroQFT.InsertionOSEndpointEnvelope
import NonzeroQFT.InsertionOSLabelEndpoint

/-! The logarithmic growth bound (A34) for each compact positive-time word. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ}
variable {i : Fin 3} {t B Q : ℝ}

/-- Each fixed endpoint word has a growth constant uniform in the insertion power and the
smearing radius. The length of the word is the degree in the polynomial factor of (A34). -/
theorem exists_smear_pow_word_norm_sq_le (D : Datum μ (coordinateFieldMirror i)) (ht : 0 < t)
    (hm : ProbeMomentsConverge ν.val p a μ) (ha : ∀ j, 0 < a j)
    (hR : ∀ f : Fin 2 → RealTest,
      mixedMoment μ (fun j => (coordinateFieldMirror i).reflectTest (f j)) = mixedMoment μ f)
    (hB : 1 ≤ B) (hQ : 0 ≤ Q) (control : SmearControl μ i t B Q)
    (u : Word (coordinateFieldMirror i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε) (hεt : ε < t / 8) (N : ℕ),
      ‖(smear D ht hε hεt ^ N) (word D u)‖ ^ 2 ≤
        C * ((N : ℝ) + 1) ^ (2 * u.length) * (B * Real.log (Real.exp 1 + N)) ^ N := by
  classical
  choose E hE using fun j : Fin u.length => (u.get j).exists_endpoint_envelope_pos_mass ht
  let S := ∑ j : Fin u.length, Real.sqrt (∫ ω, (ω (E j)) ^ 2 ∂μ.toMeasure)
  let L := max (S ^ 2) (∑ j : Fin u.length, (∫ x, E j x) * Q)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
  have hL : 0 ≤ L := (sq_nonneg S).trans (le_max_left _ _)
  have hvariance (j : Fin u.length) : Real.sqrt (∫ ω, (ω (E j)) ^ 2 ∂μ.toMeasure) ≤ S :=
    Finset.single_le_sum (fun k _ => Real.sqrt_nonneg (∫ ω, (ω (E k)) ^ 2 ∂μ.toMeasure)) (Finset.mem_univ j)
  have hmass (j : Fin u.length) : (∫ x, E j x) * Q ≤ L :=
    (Finset.single_le_sum (fun k _ => mul_nonneg (hE k).2.2.2.le hQ) (Finset.mem_univ j)).trans (le_max_right _ _)
  have hEpos (j : Fin u.length) (x : Point 2) : 0 ≤ E j x :=
    (abs_nonneg _).trans ((hE j).2.2.1 x)
  have hEside (j : Fin u.length) (x : Point 2) (hx : E j x ≠ 0) : -t / 8 < x i :=
    (hE j).2.1 (subset_tsupport _ hx)
  have hmax : 0 ≤ max 1 L := (show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_left _ _)
  refine ⟨(2 * ((u.length : ℝ) + 1) * max 1 L) ^ (2 * u.length), by positivity, ?_⟩
  intro ε hε hεt N
  let v : Point 2 := Pi.single i 1
  let s := (((N : ℝ) * t) • v)
  let b := midpointProbe i ht hε hεt
  let f := chainTest (coordinate_isForwardNormal i) ht.le b u N
  let chain := chainEmbedding N u.length
  let label (z : Fin (N + u.length) × Fin 2) (hz : ¬ z.1.val < N) : Fin u.length :=
    ⟨z.1.val - N, by have := z.1.isLt; omega⟩
  let F (z : Fin (N + u.length) × Fin 2) : RealTest :=
    if hz : z.1.val < N then f z
    else endpointTransform (coordinateFieldMirror i) s (decide (z.2 = 0)) (E (label z hz))
  have hunit (j : Fin (2 * N)) : IsUnitBumpAt (f (chain j))
      (insertionRowCenter (((1 / 2 - (N : ℝ)) * t) • v) v t j) ε :=
    chainTest_isUnitBumpAt (coordinate_isForwardNormal i) ht.le b u N
      (coordinateFieldMirror_reflect_isometry i) (midpointProbe_isUnitBumpAt i ht hε hεt) j
  have hFchain (j : Fin (2 * N)) : F (chain j) = f (chain j) :=
    dite_eq_left ((mem_range_chainEmbedding_iff N u.length _).mp ⟨j, rfl⟩)
  have hEnvelopeEnd (z : Fin (N + u.length) × Fin 2) (hz : ¬ z.1.val < N) :
      F z = endpointTransform (coordinateFieldMirror i) s (decide (z.2 = 0)) (E (label z hz)) :=
    dite_eq_right hz
  have hfend (z : Fin (N + u.length) × Fin 2) (hz : ¬ z.1.val < N) :
      f z = endpointTransform (coordinateFieldMirror i) s (decide (z.2 = 0)) (u.get (label z hz)).val := by
    have hidx : z.1 = Fin.natAdd N (label z hz) := Fin.ext (by dsimp [label]; omega)
    calc
      f z = f (Fin.natAdd N (label z hz), z.2) := congrArg f (Prod.ext hidx rfl)
      _ = _ := chainTest_endpoint (coordinate_isForwardNormal i) ht.le b u N (label z hz, z.2)
  have hcomp (z : Fin (N + u.length) × Fin 2) : HasCompactSupport (F z : Point 2 → ℝ) := by
    by_cases hz : z.1.val < N
    · obtain ⟨j, rfl⟩ := (mem_range_chainEmbedding_iff N u.length _).mpr hz
      rw [hFchain]
      exact (hunit j).hasCompactSupport
    · rw [hEnvelopeEnd z hz]
      exact hasCompactSupport_endpointTransform _ _ _ (hE (label z hz)).1
  have habs (z : Fin (N + u.length) × Fin 2) (x : Point 2) : |f z x| ≤ F z x := by
    by_cases hz : z.1.val < N
    · obtain ⟨j, rfl⟩ := (mem_range_chainEmbedding_iff N u.length _).mpr hz
      rw [hFchain, abs_of_nonneg ((hunit j).nonneg x)]
    · rw [hfend z hz, hEnvelopeEnd z hz]
      exact endpointTransform_abs_le _ _ _ (hE (label z hz)).2.2.1 x
  have hrow (j : Fin (2 * N)) :
      1 + (∑ l ∈ Finset.univ.erase j, ∫ ω, ω (F (chain j)) * ω (F (chain l)) ∂μ.toMeasure) ≤
        B * Real.log (Real.exp 1 + N) := by
    simpa only [hFchain] using control.row N ε hεt.le (fun j => f (chain j)) hunit j
  have hedge (z : Fin (N + u.length) × Fin 2) (hz : z ∉ Set.range chain) (w : Fin (N + u.length) × Fin 2)
      (_hzw : w ≠ z) : (∫ ω, ω (F z) * ω (F w) ∂μ.toMeasure) ≤ L := by
    have hz' : ¬ z.1.val < N := fun hj => hz ((mem_range_chainEmbedding_iff N u.length z).mpr hj)
    rw [hEnvelopeEnd z hz']
    by_cases hw : w ∈ Set.range chain
    · obtain ⟨j, rfl⟩ := hw
      rw [hFchain]
      exact (control.edge N ε hεt.le j (decide (z.2 = 0)) (E (label z hz')) (f (chain j))
        (hE _).1 (hEpos _) (hE _).2.2.2 (hEside _) (hunit j)).trans (hmass _)
    · have hw' : ¬ w.1.val < N := fun hj => hw ((mem_range_chainEmbedding_iff N u.length w).mpr hj)
      rw [hEnvelopeEnd w hw']
      refine (le_abs_self _).trans ((abs_integral_endpoint_mul_le D hR (decide (z.2 = 0))
        (decide (w.2 = 0)) s s (E (label z hz')) (E (label w hw'))).trans ?_)
      exact (mul_le_mul (hvariance _) (hvariance _) (Real.sqrt_nonneg _) hS).trans
        ((pow_two S).symm.le.trans (le_max_left _ _))
  rw [smear_pow_word_norm_sq D ht hε hεt u N]
  exact (le_abs_self _).trans
    (hm.abs_chain_moment_le ha N u.length f F hcomp habs chain hB hL hrow hedge)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
