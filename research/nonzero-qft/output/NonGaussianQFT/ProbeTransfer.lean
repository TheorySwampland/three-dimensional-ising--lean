module

public import NonGaussianQFT.ProbeRescaling
public import NonzeroQFT.HermiteCompactness
import NonzeroQFT.Center
import NonzeroQFT.CurrentStep
import NonzeroQFT.HankelPacket
import NonzeroQFT.JointMeasureCutoff
import NonzeroQFT.MomentNormalization
import NonzeroQFT.OSCutoffProduct
import NonzeroQFT.OSTensorPower
import NonzeroQFT.SelectionVariance
import NonzeroQFT.WickGrowth

/-! Strict positivity of every probe variance and transfer of the fourth-moment
discrepancy to arbitrary probe units. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped Topology

/-- First Griffiths inequality in the limit, for arbitrary nonnegative Schwartz tests. -/
theorem ProbeMomentsConverge.mixedMoment_nonneg {ν : CriticalState} {q : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} (hm : ProbeMomentsConverge ν q a μ)
    (ha : ∀ j, 0 < a j) {n : ℕ} (f : Fin n → RealTest) (hf : ∀ i x, 0 ≤ f i x) :
    0 ≤ mixedMoment μ f := by
  obtain ⟨F, hF⟩ := exists_realTensor n f
  apply ge_of_tendsto' (hm n f).2.2
  intro j
  have he := cutoffJointMoment_eq_mixedMoment ν q (isMagnetizationAtMesh (ha j)) f F hF
  rw [← integral_cutoffJointMeasure ν q (ha j)] at he
  change 0 ≤ RCLike.re ((mixedMoment (probeFieldLaw ν q (a j)) f : ℝ) : ℂ)
  rw [← he, ← integral_re (integrable_cutoffJointMeasure ν q (ha j) F)]
  apply integral_nonneg
  intro x
  change 0 ≤ (F x).re
  rw [hF, Complex.ofReal_re]
  exact Finset.prod_nonneg fun i _ => hf i (x i)

/-- A positive multiple of the compact selection probe is dominated by finitely
many translates of any nonzero nonnegative Schwartz probe. -/
private theorem exists_selectionProbe_le_shift_sum (p : NormalizationProbe) :
    ∃ δ > (0 : ℝ), ∃ S : Finset (Point 2), ∀ x,
      δ * selectionProbe.test x ≤ (∑ v ∈ S, shiftProbe v p.test) x := by
  have hne : ∃ y, p.test y ≠ 0 := by
    by_contra! h
    exact p.nonzero (SchwartzMap.ext h)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨δ, hδ, hyδ⟩ := exists_between (lt_of_le_of_ne (p.nonnegative y) hy.symm)
  let U (v : Point 2) := {x | δ < shiftProbe v p.test x}
  have hopen (v) : IsOpen (U v) := isOpen_lt continuous_const (shiftProbe v p.test).continuous
  have hcover : tsupport selectionProbe.test ⊆ ⋃ v, U v := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x - y, by simpa [U] using hyδ⟩
  obtain ⟨S, hS⟩ := IsCompact.elim_finite_subcover selectionProbe_compact U hopen hcover
  refine ⟨δ, hδ, S, fun x => ?_⟩
  rw [sum_apply]
  have hnn (v) (_ : v ∈ S) : 0 ≤ shiftProbe v p.test x := p.nonnegative _
  by_cases hx : selectionProbe.test x = 0
  · rw [hx, mul_zero]
    exact Finset.sum_nonneg hnn
  obtain ⟨v, hv, hvx⟩ := Set.mem_iUnion₂.mp (hS (subset_closure hx))
  exact (mul_le_of_le_one_right hδ.le (selectionProbe_le_one x)).trans
    ((le_of_lt hvx).trans (Finset.single_le_sum hnn hv))

/-- The cutoff normalization of the selection probe passes to the limit. -/
theorem IsProbeTangent.selectionProbe_secondMoment {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    (∫ ω : TemperedField, (ω selectionProbe.test)^2 ∂μ.toMeasure) = 1 := by
  have hsecond : Tendsto (fun j => ∫ ω : TemperedField, (ω selectionProbe.test)^2
      ∂(probeFieldLaw ν selectionProbe (inverseScale N j)).toMeasure)
      atTop (𝓝 (∫ ω : TemperedField, (ω selectionProbe.test)^2 ∂μ.toMeasure)) := by
    simpa only [mixedMoment, Fin.prod_const] using (hm 2 (fun _ => selectionProbe.test)).2.2
  refine tendsto_nhds_unique_of_eventuallyEq hsecond tendsto_const_nhds
    (Eventually.of_forall fun j => ?_)
  have hp : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hz := (ν.selectionProbe_variance (N j) hp (isMagnetizationAtMesh (ht.1.1 j))).1
  exact Real.sqrt_eq_one.mp ((probeFieldLaw_sqrt_secondMoment ν selectionProbe selectionProbe
    (ht.1.1 j)).trans (div_self hz.ne'))

/-- Every nonzero nonnegative probe has strictly positive second moment. If it
vanished, stationarity would make each translated field evaluation vanish almost
surely. Their finite sum dominates a multiple of the selection probe, contradicting
the first Griffiths inequality paired with that probe. -/
theorem IsProbeTangent.probe_secondMoment_pos {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) (p : NormalizationProbe) :
    0 < ∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure := by
  have hp (j : ℕ) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hT := translationInvariantMoments_of_tangent ν selectionProbe ht.1 hw hm
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun hz => ?_
  have hzero (v : Point 2) : ∀ᵐ ω : TemperedField ∂μ.toMeasure, ω (shiftProbe v p.test) = 0 := by
    have he : (∫ ω : TemperedField, (ω (shiftProbe v p.test))^2 ∂μ.toMeasure) = 0 := by
      simpa only [mixedMoment, Fin.prod_const] using
        (hT 2 (fun _ => p.test) v).trans (by simpa only [mixedMoment, Fin.prod_const] using hz.symm)
    have hi : Integrable (fun ω : TemperedField => (ω (shiftProbe v p.test))^2) μ.toMeasure := by
      simpa only [Fin.prod_const] using (hm 2 (fun _ => shiftProbe v p.test)).1
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp he] with ω hω
    exact sq_eq_zero_iff.mp hω
  obtain ⟨δ, hδ, S, hS⟩ := exists_selectionProbe_le_shift_sum p
  let g := (∑ v ∈ S, shiftProbe v p.test) - δ • selectionProbe.test
  have hg (x) : 0 ≤ g x := by
    simp only [g, sub_apply, smul_apply, smul_eq_mul]
    exact sub_nonneg.mpr (hS x)
  have hpair : 0 ≤ ∫ ω : TemperedField, ω selectionProbe.test * ω g ∂μ.toMeasure := by
    have hn : ∀ i x, 0 ≤ ![selectionProbe.test, g] i x := by
      intro i x
      fin_cases i
      · exact selectionProbe.nonnegative x
      · exact hg x
    simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using hm.mixedMoment_nonneg ht.1.1 _ hn
  have he : (∫ ω : TemperedField, ω selectionProbe.test * ω g ∂μ.toMeasure) =
      -δ * ∫ ω : TemperedField, (ω selectionProbe.test)^2 ∂μ.toMeasure := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    have hall : ∀ᵐ ω : TemperedField ∂μ.toMeasure, ∀ v ∈ S, ω (shiftProbe v p.test) = 0 :=
      (eventually_all_finset S).mpr fun v _ => hzero v
    filter_upwards [hall] with ω hω
    simp only [g, map_sub, map_sum, Finset.sum_eq_zero hω, map_smul, smul_eq_mul]
    ring
  rw [he, ht.selectionProbe_secondMoment hm, mul_one] at hpair
  exact (neg_lt_zero.mpr hδ).not_ge hpair

/-- Scalar changes of field units act homogeneously on the moments of a test. -/
theorem integral_pow_fieldLaw_smul (μ : FieldLaw) (c : ℝ) (f : RealTest) (n : ℕ) :
    (∫ ω : TemperedField, (ω f)^n ∂(μ.map (fun ω => c • ω)).toMeasure) =
      c^n * ∫ ω : TemperedField, (ω f)^n ∂μ.toMeasure := by
  have hcont : Continuous (fun ω : TemperedField => (ω f)^n) := (continuous_eval_const f).pow n
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_const_smul c).measurable.aemeasurable hcont.measurable.aestronglyMeasurable]
  simp only [smul_apply, smul_eq_mul, mul_pow, integral_const_mul]

/-- The non-Gaussian fourth-moment witness at the selection probe survives
normalization by any other probe, without changing the mesh. -/
theorem IsProbeTangent.changeProbe_fourth_ne {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ)
    (hd : (∫ ω : TemperedField, (ω selectionProbe.test)^4 ∂μ.toMeasure) ≠
      3 * (∫ ω : TemperedField, (ω selectionProbe.test)^2 ∂μ.toMeasure)^2)
    (p : NormalizationProbe) :
    ∃ η : FieldLaw, IsProbeTangent ν p (inverseScale N) η ∧
      (∫ ω : TemperedField, ω selectionProbe.test ∂η.toMeasure) = 0 ∧
      (∫ ω : TemperedField, (ω selectionProbe.test)^4 ∂η.toMeasure) ≠
        3 * (∫ ω : TemperedField, (ω selectionProbe.test)^2 ∂η.toMeasure)^2 := by
  have hpos := ht.probe_secondMoment_pos hm p
  let c := (Real.sqrt (∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  refine ⟨μ.map (fun ω => c • ω), ht.changeProbe_of_pos hm p hpos, ?_, ?_⟩
  · have hcenter := hm.centered fun f => Eventually.of_forall fun j =>
      (probeFieldLaw_centered ν selectionProbe (ht.1.1 j) f).2
    simpa only [pow_one, hcenter, mul_zero] using
      integral_pow_fieldLaw_smul μ c selectionProbe.test 1
  · intro h
    rw [integral_pow_fieldLaw_smul, integral_pow_fieldLaw_smul] at h
    apply hd
    apply mul_left_cancel₀ (pow_ne_zero 4 hc.ne')
    rw [h]
    ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
