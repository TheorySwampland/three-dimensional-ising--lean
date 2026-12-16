module

public import AtlasTangent.Common
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
public import NonzeroQFT.SelectionInput
import NonzeroQFT.EuclideanCutoff
import NonzeroQFT.SelectionGibbs
import NonzeroQFT.Magnetization
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! Compare normalization at arbitrary small mesh to that of a fixed bump
at reciprocal integer mesh by translating its lattice support. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (selectionProbe spinCorrelation
  selectionProbeBump selectionProbe_le_one selectionProbe_zero translationSite
  norm_latticePoint_translationSite_sub_le continuous_spinAtom isMagnetizationAtMesh
  summable_norm_latticePoint)

/-- The compact bump used to select scales, viewed as a normalization test. -/
def selectionTest : NormalizationTest :=
  ⟨selectionProbe.test, selectionProbe.nonnegative, selectionProbe.nonzero⟩

/-- The spin pair expansion converges absolutely even when the test is not
compactly supported. The diagonal is included. -/
theorem normalization_sq_hasSum (ν : CriticalState) (p : NormalizationTest)
    {a : ℝ} (ha : 0 < a) :
    HasSum (fun z : Site × Site =>
      (a ^ 3 * p.test (latticePoint a z.1)) * (a ^ 3 * p.test (latticePoint a z.2)) *
        spinCorrelation ν (z.2 - z.1)) ((normalization ν p a) ^ 2) := by
  let w (x : Site) := a ^ 3 * p.test (latticePoint a x)
  let F (z : Site × Site) (σ : SpinConfiguration) :=
    spinAtom a σ z.1 p.test * spinAtom a σ z.2 p.test
  have hs (σ : SpinConfiguration) :
      (∑' z, F z σ) = (rawMagnetization a σ p.test) ^ 2 := by
    have h := hasSum_apply ((isMagnetizationAtMesh ha).1 σ) p.test
    rw [sq]
    exact (h.mul h (summable_mul_of_summable_norm h.summable.norm h.summable.norm)).tsum_eq
  have hint (z : Site × Site) : Integrable (F z) ν.val.toMeasure := by
    have hc (y : Site) : Continuous (fun σ => spinAtom a σ y p.test) :=
      (continuous_eval_const p.test).comp (continuous_spinAtom a y)
    exact ((hc z.1).mul (hc z.2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hterm (σ : SpinConfiguration) (y : Site) :
      spinAtom a σ y p.test = w y * spinValue σ y := mul_right_comm _ _ _
  have hsum : Summable fun z => ∫ σ, ‖F z σ‖ ∂ν.val.toMeasure := by
    have hnorm (σ : SpinConfiguration) (y : Site) : ‖spinAtom a σ y p.test‖ = ‖w y‖ := by
      rw [hterm]
      cases h : σ y <;> simp [spinValue, h]
    have hw : Summable fun y => ‖w y‖ := by
      have ht : Summable fun y => ‖p.test (latticePoint a y)‖ :=
        summable_norm_latticePoint ha p.test
      simpa only [w, norm_mul] using ht.mul_left ‖a ^ 3‖
    simp only [F, norm_mul, hnorm, integral_const, probReal_univ, one_smul]
    exact hw.mul_of_nonneg hw (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hc (x y : Site) :
      (∫ σ, spinValue σ x * spinValue σ y ∂ν.val.toMeasure) = spinCorrelation ν (y - x) :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.correlate ν x y
  have hpair (z : Site × Site) : (∫ σ, F z σ ∂ν.val.toMeasure) =
      w z.1 * w z.2 * spinCorrelation ν (z.2 - z.1) := by
    simp only [F, hterm, mul_mul_mul_comm (w z.1) _ (w z.2), integral_const_mul, hc]
  rw [normalization, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  simpa only [hs, hpair, w] using hasSum_integral_of_summable_integral_norm hint hsum

/-- At every positive mesh the contribution at the origin is nonzero. -/
theorem selectionTest_normalization_pos (ν : CriticalState) {a : ℝ} (ha : 0 < a) :
    0 < normalization ν selectionTest a := by
  have h := AtlasTangent.singleSite_le_secondMoment ν ha selectionProbe.test
    selectionProbe.nonnegative 0
  have hz : ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint a 0 = 0 := by
    ext i
    simp [ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint]
  rw [hz, selectionProbe_zero, mul_one] at h
  exact Real.sqrt_pos.mpr ((pow_pos (pow_pos ha _) _).trans_le h)

/-- A comparison of sampled tests survives a lattice translation and
controls the cell weights after variance normalization. -/
theorem normalization_compare_of_translate (ν : CriticalState) (p q : NormalizationTest)
    {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (hq : 0 < normalization ν q b) (d : Site)
    (hdom : ∀ x, ε * q.test (latticePoint b x) ≤ p.test (latticePoint a (x + d))) :
    0 < normalization ν p a ∧
      (normalization ν p a)⁻¹ * a ^ 3 ≤ ε⁻¹ * ((normalization ν q b)⁻¹ * b ^ 3) := by
  have hweighted (x : Site) :
      (ε * a ^ 3) * (b ^ 3 * q.test (latticePoint b x)) ≤
        b ^ 3 * (a ^ 3 * p.test (latticePoint a (x + d))) := by
    calc
      _ = b ^ 3 * (a ^ 3 * (ε * q.test (latticePoint b x))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hdom x) (pow_nonneg ha.le _)) (pow_nonneg hb.le _)
  have hle : ε * a ^ 3 * normalization ν q b ≤ b ^ 3 * normalization ν p a := by
    have hnp : 0 ≤ normalization ν p a := Real.sqrt_nonneg _
    refine le_of_sq_le_sq ?_ (mul_nonneg (pow_nonneg hb.le _) hnp)
    rw [mul_pow, mul_pow (b ^ 3)]
    let e := Equiv.prodCongr (Equiv.addRight d) (Equiv.addRight d)
    refine hasSum_le ?_ ((normalization_sq_hasSum ν q hb).mul_left _)
      ((e.hasSum_iff.mpr (normalization_sq_hasSum ν p ha)).mul_left _)
    rintro ⟨x, y⟩
    simp only [Function.comp_apply, e, Equiv.prodCongr_apply, Equiv.coe_addRight, Prod.map,
      add_sub_add_right_eq_sub]
    have halg (r s t G : ℝ) : r ^ 2 * (s * t * G) = (r * s) * (r * t) * G := by ring
    rw [halg, halg (b ^ 3)]
    apply mul_le_mul_of_nonneg_right _
      (ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.spinCorrelation_nonneg ν _)
    exact mul_le_mul (hweighted x) (hweighted y)
      (mul_nonneg (mul_nonneg hε.le (pow_nonneg ha.le _))
        (mul_nonneg (pow_nonneg hb.le _) (q.nonnegative _)))
      (mul_nonneg (pow_nonneg hb.le _) (mul_nonneg (pow_nonneg ha.le _) (p.nonnegative _)))
  have hp := pos_of_mul_pos_right
    ((mul_pos (mul_pos hε (pow_pos ha _)) hq).trans_le hle) (pow_nonneg hb.le _)
  refine ⟨hp, ?_⟩
  field_simp
  linarith only [hle]

/-- A nonzero nonnegative test is uniformly positive on a small open ball. -/
private theorem exists_positive_ball (p : NormalizationTest) :
    ∃ (v : Point 2) (δ ε : ℝ), 0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧
      ∀ y, ‖y - v‖ < 4 * δ → ε ≤ p.test y := by
  obtain ⟨v, hv⟩ : ∃ v, p.test v ≠ 0 := by
    by_contra! hz
    exact p.nonzero (SchwartzMap.ext hz)
  obtain ⟨ε, hε, hεv⟩ := exists_between ((p.nonnegative v).lt_of_ne hv.symm)
  have h := (p.test.continuous.tendsto v).eventually (eventually_gt_nhds hεv)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨v, min (r / 4) 1, ε, by positivity, min_le_right _ _, hε, ?_⟩
  intro y hy
  apply le_of_lt
  apply hball
  rw [dist_eq_norm]
  linarith only [hy, min_le_left (r / 4) 1]

/-- Round the center in lattice units. The rescaled selection bump and
the rounding error together fit inside the positive ball. -/
private theorem translated_bump_le (p : NormalizationTest)
    {v : Point 2} {δ ε a : ℝ} {N : ℕ} (ha : 0 < a) (haδ : a < δ)
    (hN : 0 < N) (haN : a * (N : ℝ) ≤ 2 * δ) (hε : 0 < ε)
    (hball : ∀ y, ‖y - v‖ < 4 * δ → ε ≤ p.test y) (x : Site) :
    ε * selectionTest.test (latticePoint (N : ℝ)⁻¹ x) ≤
      p.test (latticePoint a (x + translationSite a v)) := by
  by_cases hx : selectionTest.test (latticePoint (N : ℝ)⁻¹ x) = 0
  · rw [hx, mul_zero]
    exact p.nonnegative _
  refine (mul_le_of_le_one_right hε.le (selectionProbe_le_one _)).trans (hball _ ?_)
  change latticePoint (N : ℝ)⁻¹ x ∈ Function.support selectionProbeBump at hx
  rw [selectionProbeBump.support_eq, Metric.mem_ball, dist_zero_right] at hx
  have hsmall : ‖latticePoint (N : ℝ)⁻¹ x‖ ≤ 1 := by
    change ‖latticePoint (N : ℝ)⁻¹ x‖ < 1 / 2 at hx
    linarith
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hx' : latticePoint a x = (a * (N : ℝ)) • latticePoint (N : ℝ)⁻¹ x := by
    ext i
    simp only [latticePoint, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hb : ‖latticePoint a x‖ ≤ 2 * δ := by
    rw [hx', norm_smul, Real.norm_of_nonneg (mul_pos ha hn).le]
    exact (mul_le_of_le_one_right (mul_pos ha hn).le hsmall).trans haN
  have hsite : latticePoint a (x + translationSite a v) =
      latticePoint a x + latticePoint a (translationSite a v) := by
    ext i
    simp [latticePoint, mul_add]
  rw [hsite, add_sub_assoc]
  apply lt_of_le_of_lt (norm_add_le _ _)
  have hv : ‖latticePoint a (translationSite a v) - v‖ ≤ a :=
    norm_latticePoint_translationSite_sub_le ha v
  linarith only [hb, hv, haδ, ha]

/-- The constants depend only on the test. For every sufficiently small
positive mesh, the reciprocal integer comparison uses the radius ⌈δ/a⌉. -/
theorem exists_small_mesh_comparison (p : NormalizationTest) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
      ∀ (ν : CriticalState) (a : ℝ), 0 < a → a < δ →
        let N := ⌈δ / a⌉₊
        δ ≤ a * (N : ℝ) ∧ a * (N : ℝ) ≤ 2 * δ ∧ 0 < normalization ν p a ∧
          (normalization ν p a)⁻¹ * a ^ 3 ≤
            C * ((normalization ν selectionTest (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹) ^ 3) := by
  obtain ⟨v, δ, ε, hδ, hδ₁, hε, hball⟩ := exists_positive_ball p
  refine ⟨δ, ε⁻¹, hδ, hδ₁, inv_pos.mpr hε, ?_⟩
  intro ν a ha haδ
  let N := ⌈δ / a⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (div_pos hδ ha)
  have hlow : δ ≤ a * (N : ℝ) := (div_le_iff₀' ha).mp (Nat.le_ceil _)
  have hupp : a * (N : ℝ) ≤ 2 * δ := by
    have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (div_pos hδ ha).le) ha
    rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one] at h
    exact h.le.trans (by linarith only [haδ])
  have hb : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  exact ⟨hlow, hupp, normalization_compare_of_translate ν p selectionTest ha hb hε
    (selectionTest_normalization_pos ν hb) (translationSite a v)
    (translated_bump_le p ha haδ hN hupp hε hball)⟩

/-- On any vanishing mesh sequence, a single uniform constant suffices.
No monotonicity or subsequence extraction is needed. -/
theorem exists_mesh_comparison (ν : CriticalState) (p : NormalizationTest)
    {a : ℕ → ℝ} (ha : IsVanishingMesh a) :
    ∃ (N : ℕ → ℕ) (δ C : ℝ), (∀ j, 0 < N j) ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
      ∀ᶠ j in atTop, δ ≤ a j * (N j : ℝ) ∧ 0 < normalization ν p (a j) ∧
        (normalization ν p (a j))⁻¹ * (a j) ^ 3 ≤
          C * ((normalization ν selectionTest (N j : ℝ)⁻¹)⁻¹ * ((N j : ℝ)⁻¹) ^ 3) := by
  obtain ⟨δ, C, hδ, hδ₁, hC, h⟩ := exists_small_mesh_comparison p
  refine ⟨fun j => ⌈δ / a j⌉₊, δ, C, fun j => Nat.ceil_pos.mpr (div_pos hδ (ha.1 j)),
    hδ, hδ₁, hC, ?_⟩
  filter_upwards [ha.2.eventually (eventually_lt_nhds hδ)] with j hj
  obtain ⟨hlow, _, hp, hle⟩ := h ν (a j) (ha.1 j) hj
  exact ⟨hlow, hp, hle⟩

end IsingI
end
