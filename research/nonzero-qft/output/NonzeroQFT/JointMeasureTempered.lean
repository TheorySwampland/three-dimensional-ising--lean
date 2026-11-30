module

public import NonzeroQFT.JointMeasure
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Temperate growth and full Schwartz representation of joint correlation measures. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped BigOperators ContDiff ENNReal Topology

private def radialQuadratic {n : ℕ} (x : Config 2 n) : ℝ :=
  1 + ∑ i : Fin n, ∑ j : Fin 3, x i j ^ 2

private theorem radialQuadratic_pos {n : ℕ} (x : Config 2 n) : 0 < radialQuadratic x := by
  unfold radialQuadratic
  positivity

private theorem decayWeight_le_product {n : ℕ} (s : ℕ) (x : Config 2 n) :
    (radialQuadratic x ^ (n * s))⁻¹ ≤ ∏ i, insertionDecay s (x i) := by
  let t (i : Fin n) := Real.sqrt (1 + ∑ j : Fin 3, x i j ^ 2) ^ s
  have ht (i : Fin n) : 0 < t i := by dsimp [t]; positivity
  have hmul : (∏ i, t i) ≤ radialQuadratic x ^ (n * s) := by
    calc
      _ ≤ ∏ _i : Fin n, radialQuadratic x ^ s := by
        apply Finset.prod_le_prod₀ (fun i _ => (ht i).le)
        intro i _
        apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
        have hi : 1 + ∑ j : Fin 3, x i j ^ 2 ≤ radialQuadratic x := by
          unfold radialQuadratic
          gcongr
          exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg (x k j))
            (Finset.mem_univ i)
        refine (Real.sqrt_le_sqrt hi).trans (Real.sqrt_le_self_iff.mpr (Or.inr ?_))
        unfold radialQuadratic
        exact le_add_of_nonneg_right (by positivity)
      _ = _ := by simp [← pow_mul, Nat.mul_comm n s]
  change _ ≤ ∏ i, (t i)⁻¹
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (Finset.prod_pos fun i _ => ht i) hmul

private theorem cutoff_re_le_weighted {ν : CriticalState} {p : NormalizationProbe}
    {a : ℝ} (ha : 0 < a) {n : ℕ} (f : Test 2 n) (s : ℕ) (B : ℝ)
    (hf : ∀ x, (f x).re ≤ ∏ i, insertionDecay s (x i))
    (hB : ∀ A : Finset (Fin n → Site),
      ∑ z ∈ A, ‖cutoffSpinCorrelation ν.val p a z‖ *
        ∏ i, insertionDecay s (latticePoint a (z i)) ≤ B) :
    (cutoffJointMoment ν.val p a n f).re ≤ B := by
  have hs := (hasSum_cutoffSpinCorrelation ν.val p a f
    (summable_norm_joint_latticePoint ha n f)).mapL Complex.reCLM
  apply le_of_tendsto hs
  refine Eventually.of_forall fun A => (Finset.sum_le_sum fun z _ => ?_).trans (hB A)
  have hpos := ν.cutoffSpinCorrelation_nonneg p ha z
  rw [Real.norm_of_nonneg hpos]
  change ((cutoffSpinCorrelation ν.val p a z : ℂ) * f (fun i => latticePoint a (z i))).re ≤ _
  rw [Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (hf _) hpos

private theorem integrable_radialWeight_of_jointLimit {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {M : MomentDistribution}
    {n : ℕ} {ρ : Measure (Config 2 n)} (hρ : RepresentsJointMeasure M n ρ)
    (hc : CutoffJointConvergenceAlong ν.val p a M l) (ha : ∀ j, 0 < a j)
    (s : ℕ) (B : ℝ)
    (hB : ∀ᶠ j in l, ∀ A : Finset (Fin n → Site),
      ∑ z ∈ A, ‖cutoffSpinCorrelation ν.val p (a j) z‖ *
        ∏ i, insertionDecay s (latticePoint (a j) (z i)) ≤ B) :
    Integrable (fun x : Config 2 n => (radialQuadratic x ^ (n * s))⁻¹) ρ := by
  have : ρ.Regular := hρ.1
  let w (x : Config 2 n) := (radialQuadratic x ^ (n * s))⁻¹
  have hw : ContDiff ℝ ∞ w := by
    have hbase : ContDiff ℝ ∞ (radialQuadratic (n := n)) := by
      unfold radialQuadratic
      fun_prop
    exact (hbase.pow _).inv fun x => pow_ne_zero _ (radialQuadratic_pos x).ne'
  have hw₀ (x : Config 2 n) : 0 ≤ w x := (inv_pos.mpr (pow_pos (radialQuadratic_pos x) _)).le
  let K (r : ℕ) := Metric.closedBall (0 : Config 2 n) ((r : ℝ) + 1)
  let I (r : ℕ) := (K r).indicator (fun x => ENNReal.ofReal (w x))
  have hI (r : ℕ) : Measurable (I r) :=
    (hw.continuous.measurable.ennreal_ofReal).indicator Metric.isClosed_closedBall.measurableSet
  have hmono : Monotone I := by
    intro r u hru x
    by_cases hx : x ∈ K r
    · have hy : x ∈ K u := Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hru 1) hx
      simp [I, hx, hy]
    · simp [I, hx]
  have hwI : (fun x => ENNReal.ofReal (w x)) = fun x => ⨆ r, I r x := by
    funext x
    apply le_antisymm
    · obtain ⟨r, hr⟩ := exists_nat_ge ‖x‖
      have hx : x ∈ K r := by
        simp only [K, Metric.mem_closedBall, dist_zero_right]
        linarith
      exact le_iSup_of_le r (by simp [I, hx])
    · apply iSup_le
      intro r
      by_cases hx : x ∈ K r <;> simp [I, hx]
  have htrunc (r : ℕ) : (∫⁻ x, I r x ∂ρ) ≤ ENNReal.ofReal B := by
    let b : ContDiffBump (0 : Config 2 n) := ⟨(r : ℝ) + 1, (r : ℝ) + 2, by positivity, by linarith⟩
    have hbcompact : HasCompactSupport fun x => b x * w x := b.hasCompactSupport.mul_right
    let fReal := hbcompact.toSchwartzMap (b.contDiff.mul hw)
    let f : Test 2 n := fReal.postcompCLM Complex.ofRealCLM
    have hf (x : Config 2 n) : f x = (↑(b x * w x) : ℂ) := rfl
    have hcompact : HasCompactSupport (f : Config 2 n → ℂ) :=
      hbcompact.comp_left (g := Complex.ofReal) rfl
    have hbound : (M n f).re ≤ B := by
      apply le_of_tendsto ((Complex.continuous_re.tendsto _).comp (hc n f))
      filter_upwards [hB] with j hj
      apply cutoff_re_le_weighted (ha j) f s B _ hj
      intro x
      rw [hf, Complex.ofReal_re]
      exact (mul_le_of_le_one_left (hw₀ x) b.le_one).trans (decayWeight_le_product s x)
    have hint : Integrable (fun x => b x * w x) ρ :=
      (b.continuous.mul hw.continuous).integrable_of_hasCompactSupport hbcompact
    have heval := (hρ.2 f hcompact).2
    simp_rw [hf, integral_complex_ofReal] at heval
    have hi : (∫ x, b x * w x ∂ρ) ≤ B := by
      rw [heval, Complex.ofReal_re] at hbound
      exact hbound
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (b x * w x) ∂ρ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ K r
        · have hb : b x = 1 := b.one_of_mem_closedBall hx
          simp [I, hx, hb]
        · simp [I, hx]
      _ = ENNReal.ofReal (∫ x, b x * w x ∂ρ) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => mul_nonneg b.nonneg (hw₀ x))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hi
  have hfinite : (∫⁻ x, ENNReal.ofReal (w x) ∂ρ) ≠ ⊤ := by
    rw [hwI, lintegral_iSup hI hmono]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le htrunc)
  simpa only [ENNReal.toReal_ofReal (hw₀ _)] using
    integrable_toReal_of_lintegral_ne_top hw.continuous.measurable.ennreal_ofReal.aemeasurable hfinite

private theorem standardWeight_le_radialWeight {n : ℕ} (k : ℕ) (x : Config 2 n) :
    (1 + ‖x‖) ^ (-((2 * k : ℕ) : ℝ)) ≤
      (1 + (n : ℝ) * 3) ^ k * (radialQuadratic x ^ k)⁻¹ := by
  have hq : radialQuadratic x ≤ (1 + (n : ℝ) * 3) * (1 + ‖x‖) ^ 2 := by
    unfold radialQuadratic
    have hsum : (∑ i : Fin n, ∑ j : Fin 3, x i j ^ 2) ≤
        (n : ℝ) * 3 * (1 + ‖x‖) ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin 3, (1 + ‖x‖) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          have hj := (norm_le_pi_norm (x i) j).trans (norm_le_pi_norm x i)
          rw [← sq_abs (x i j), ← Real.norm_eq_abs]
          gcongr
          linarith
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [add_mul, one_mul]
    exact add_le_add (by nlinarith [norm_nonneg x]) hsum
  have hpow := pow_le_pow_left₀ (radialQuadratic_pos x).le hq k
  rw [mul_pow, ← pow_mul] at hpow
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (radialQuadratic_pos x) _)).mpr
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ (by positivity)).mpr hpow

/-- Weighted lattice growth gives temperate growth of any Radon measure representing
the cutoff limit on compactly supported Schwartz tests. -/
theorem RepresentsJointMeasure.hasTemperateGrowth_of_weighted {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {M : MomentDistribution}
    {n : ℕ} {ρ : Measure (Config 2 n)} (hρ : RepresentsJointMeasure M n ρ)
    (hc : CutoffJointConvergenceAlong ν.val p a M l) (hle : l ≤ atTop)
    (ha : ∀ j, 0 < a j) (hw : WeightedCorrelationGrowth ν.val p a) : ρ.HasTemperateGrowth := by
  cases n with
  | zero =>
    have : ρ.Regular := hρ.1
    have : IsFiniteMeasure ρ := ⟨isCompact_univ.measure_lt_top⟩
    infer_instance
  | succ n =>
    obtain ⟨s, D, _, _, hbound⟩ := hw
    let k := (n + 1) * s
    have hint := integrable_radialWeight_of_jointLimit hρ hc ha s
      (D ^ (n + 1) * Real.sqrt ((n + 1).factorial : ℝ))
      ((hbound (n + 1) (Nat.succ_pos n)).filter_mono hle)
    have hcont : Continuous (fun x : Config 2 (n + 1) =>
        (1 + ‖x‖) ^ (-((2 * k : ℕ) : ℝ))) :=
      (continuous_const.add continuous_norm).rpow_const fun x => Or.inl (by
        change (1 : ℝ) + ‖x‖ ≠ 0
        positivity)
    refine ⟨⟨2 * k, (hint.const_mul ((1 + ((n + 1 : ℕ) : ℝ) * 3) ^ k)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)⟩⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact standardWeight_le_radialWeight k x

/-- For a measure of temperate growth, compact Schwartz agreement extends by density
to all Schwartz tests. -/
theorem RepresentsJointMeasure.integral_eq_all {M : MomentDistribution} {n : ℕ}
    {ρ : Measure (Config 2 n)} (hρ : RepresentsJointMeasure M n ρ) [ρ.HasTemperateGrowth]
    (f : Test 2 n) : Integrable (f : Config 2 n → ℂ) ρ ∧ M n f = ∫ x, f x ∂ρ := by
  have hEq := Continuous.ext_on SchwartzMap.dense_hasCompactSupport
    (M n).continuous (SchwartzMap.integralCLM ℂ ρ).continuous (fun g hg => (hρ.2 g hg).2)
  exact ⟨f.integrable, congrFun hEq f⟩

/-- Each joint limit distribution is represented on all Schwartz tests by a regular
measure with temperate growth. -/
theorem CutoffJointConvergenceAlong.exists_temperedJointMeasure {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {M : MomentDistribution}
    (hc : CutoffJointConvergenceAlong ν.val p a M l) (hle : l ≤ atTop)
    (ha : ∀ j, 0 < a j) (hw : WeightedCorrelationGrowth ν.val p a) (n : ℕ) :
    ∃ ρ : Measure (Config 2 n), ρ.Regular ∧ ρ.HasTemperateGrowth ∧
      ∀ f : Test 2 n, Integrable (f : Config 2 n → ℂ) ρ ∧ M n f = ∫ x, f x ∂ρ := by
  obtain ⟨ρ, hρ⟩ := hc.exists_jointMeasure ha n
  have hg := hρ.hasTemperateGrowth_of_weighted hc hle ha hw
  exact ⟨ρ, hρ.1, hg, hρ.integral_eq_all⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
