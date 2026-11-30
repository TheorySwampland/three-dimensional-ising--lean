module

public import NonzeroQFT.HankelBump
public import NonzeroQFT.InsertionOSKernel
import Mathlib.Topology.MetricSpace.Thickening

/-! Finite positive-side partitions into weighted local Schwartz tests. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom Set
open scoped ContDiff

variable {m : FieldMirror}

/-- A compact positive-side neighborhood containing uniformly thick balls around the support. -/
theorem exists_partition_compact_room (f : Probe m)
    (hf : ∀ x ∈ tsupport (f.val : Point 2 → ℝ), 0 < m.level x) :
    ∃ K : Set (Point 2), IsCompact K ∧ (∀ x ∈ K, 0 < m.level x) ∧
      ∃ R > (0 : ℝ), ∀ x ∈ tsupport (f.val : Point 2 → ℝ), Metric.closedBall x R ⊆ K := by
  have hc : IsCompact (tsupport (f.val : Point 2 → ℝ)) := f.property.1
  obtain ⟨R, hR, hsub⟩ := hc.exists_cthickening_subset_open
    (isOpen_lt continuous_const m.continuous_level) hf
  exact ⟨_, hc.cthickening, fun _ hx => hsub hx, R, hR,
    fun _ hx => Metric.closedBall_subset_cthickening hx R⟩

/-- A smooth partition on the support of `f`, written in terms of unit-mass tests. -/
structure ProbePartition (f : Probe m) (K : Set (Point 2)) (r : ℝ) where
  size : ℕ
  center : Fin size → Point 2
  bump : Fin size → Probe m
  weight : Fin size → ℝ
  center_mem : ∀ j, center j ∈ tsupport (f.val : Point 2 → ℝ)
  unit_bump : ∀ j, IsUnitBumpAt (bump j).val (center j) r
  bump_tsupport : ∀ j, tsupport ((bump j).val : Point 2 → ℝ) ⊆ K
  weight_nonneg : ∀ j, 0 ≤ weight j
  sum_le_one : ∀ x, ∑ j, weight j * (bump j).val x ≤ 1
  sum_eq_one : ∀ x ∈ tsupport (f.val : Point 2 → ℝ), ∑ j, weight j * (bump j).val x = 1
  sum_weight_le : ∑ j, weight j ≤ (volume : Measure (Point 2)).real K

private theorem sum_ordered_piece (b : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, b i * ∏ j ∈ Finset.range i, (1 - b j)) =
      1 - ∏ i ∈ Finset.range n, (1 - b i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ih]
    ring

private theorem zero_of_mass_zero (g : RealTest) (hg : ∀ x, 0 ≤ g x)
    (hmass : (∫ x, g x) = 0) (x : Point 2) : g x = 0 := by
  by_contra hx
  have hs : (Function.support (g : Point 2 → ℝ)).Nonempty := ⟨x, hx⟩
  have hpos := (integral_pos_iff_support_of_nonneg hg g.integrable).2
    (g.continuous.isOpen_support.measure_pos volume hs)
  rw [hmass] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

private theorem exists_unit_bump_factor {g : RealTest} {c : Point 2} {r : ℝ} (hr : 0 < r)
    (h₀ : ∀ x, 0 ≤ g x) (hs : Function.support (g : Point 2 → ℝ) ⊆ Metric.closedBall c r) :
    ∃ b : RealTest, IsUnitBumpAt b c r ∧ ∀ x, (∫ y, g y) * b x = g x := by
  let w : ℝ := ∫ y, g y
  have hw : 0 ≤ w := integral_nonneg h₀
  by_cases h : w = 0
  · refine ⟨unitBumpTest c r hr, isUnitBumpAt_unitBumpTest c r hr, fun x => ?_⟩
    change w * unitBumpTest c r hr x = g x
    rw [h, zero_mul, zero_of_mass_zero g h₀ h x]
  · refine ⟨w⁻¹ • g, ⟨fun x => mul_nonneg (inv_nonneg.mpr hw) (h₀ x), ?_, ?_⟩, ?_⟩
    · change (∫ x, w⁻¹ * g x) = 1
      rw [integral_const_mul, inv_mul_cancel₀ h]
    · intro x hx
      apply hs
      intro hxg
      exact hx (show w⁻¹ * g x = 0 by rw [hxg, mul_zero])
    · intro x
      change w * (w⁻¹ * g x) = g x
      rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- Every sufficiently small radius admits a finite partition with centers on the support. -/
theorem exists_probePartition (f : Probe m) {K : Set (Point 2)} (hK : IsCompact K)
    (hKpos : ∀ x ∈ K, 0 < m.level x) {r : ℝ} (hr : 0 < r)
    (hball : ∀ x ∈ tsupport (f.val : Point 2 → ℝ), Metric.closedBall x r ⊆ K) :
    Nonempty (ProbePartition f K r) := by
  classical
  obtain ⟨C, hC, hfin, hcover⟩ := f.property.1.finite_cover_balls (half_pos hr)
  let := hfin.fintype
  let n := Fintype.card C
  let e : Fin n ≃ C := (Fintype.equivFin C).symm
  let center (i : Fin n) : Point 2 := (e i).val
  have hc (i : Fin n) : center i ∈ tsupport (f.val : Point 2 → ℝ) := hC (e i).property
  have hcover' (x : Point 2) (hx : x ∈ tsupport (f.val : Point 2 → ℝ)) :
      ∃ i : Fin n, x ∈ Metric.ball (center i) (r / 2) := by
    obtain ⟨c, hc', hx'⟩ := mem_iUnion₂.mp (hcover hx)
    exact ⟨e.symm ⟨c, hc'⟩, by simpa [center] using hx'⟩
  let base (i : Fin n) : ContDiffBump (center i) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let b (i : ℕ) (x : Point 2) : ℝ := if h : i < n then base ⟨i, h⟩ x else 0
  have hb (i : Fin n) (x : Point 2) : b i x = base i x := by simp [b, i.isLt]
  have hb₀ (i : ℕ) (x : Point 2) : 0 ≤ b i x := by
    by_cases hi : i < n
    · simpa only [b, dite_eq_left hi] using (base ⟨i, hi⟩).nonneg' x
    · simp [b, hi]
  have hb₁ (i : ℕ) (x : Point 2) : b i x ≤ 1 := by
    by_cases hi : i < n
    · simpa only [b, dite_eq_left hi] using (base ⟨i, hi⟩).le_one (x := x)
    · simp [b, hi]
  have hbcd (i : ℕ) : ContDiff ℝ ∞ (b i) := by
    by_cases hi : i < n
    · simpa only [b, dite_eq_left hi] using (base ⟨i, hi⟩).contDiff (n := ⊤)
    · simpa only [b, dite_eq_right hi] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Point 2 => (0 : ℝ)))
  let p (i : ℕ) (x : Point 2) := b i x * ∏ j ∈ Finset.range i, (1 - b j x)
  have hp₀ (i : ℕ) (x : Point 2) : 0 ≤ p i x :=
    mul_nonneg (hb₀ _ _) (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hb₁ j x))
  have hp_supp (i : Fin n) : Function.support (p i) ⊆ Metric.closedBall (center i) r := by
    intro x hx
    have hbx : base i x ≠ 0 := by
      intro hzero
      exact hx (by simp [p, hb, hzero])
    have hmem : x ∈ Function.support (base i : Point 2 → ℝ) := hbx
    rw [(base i).support_eq] at hmem
    exact Metric.ball_subset_closedBall hmem
  have hp_compact (i : Fin n) : HasCompactSupport (p i) :=
    (isCompact_closedBall (center i) r).of_isClosed_subset isClosed_closure
      (closure_minimal (hp_supp i) Metric.isClosed_closedBall)
  let g (i : Fin n) : RealTest := (hp_compact i).toSchwartzMap
    ((hbcd i).mul (contDiff_prod fun j _ => contDiff_const.sub (hbcd j)))
  have hg (i : Fin n) (x : Point 2) : g i x = p i x := rfl
  have hsum (x : Point 2) : (∑ i : Fin n, g i x) =
      1 - ∏ i ∈ Finset.range n, (1 - b i x) := by
    simp only [hg, Fin.sum_univ_eq_sum_range (fun i => p i x)]
    exact sum_ordered_piece (fun i => b i x) n
  have hle (x : Point 2) : (∑ i : Fin n, g i x) ≤ 1 := by
    rw [hsum]
    exact sub_le_self _ (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hb₁ i x))
  have heq (x : Point 2) (hx : x ∈ tsupport (f.val : Point 2 → ℝ)) :
      (∑ i : Fin n, g i x) = 1 := by
    obtain ⟨i, hi⟩ := hcover' x hx
    have hbi : b i x = 1 := (hb i x).trans
      ((base i).one_of_mem_closedBall (Metric.ball_subset_closedBall hi))
    have hzero : (∏ j ∈ Finset.range n, (1 - b j x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr i.isLt) (sub_eq_zero.mpr hbi.symm)
    rw [hsum, hzero, sub_zero]
  let w (i : Fin n) : ℝ := ∫ x, g i x
  have hw₀ (i : Fin n) : 0 ≤ w i := integral_nonneg (hp₀ i)
  have hwle : ∑ i, w i ≤ (volume : Measure (Point 2)).real K := by
    have hKm := hK.isClosed.measurableSet
    let upper := K.indicator (fun _ : Point 2 => (1 : ℝ))
    have hi : Integrable upper volume := (integrable_indicator_iff hKm).2
      (integrableOn_const hK.measure_ne_top)
    have hgi : Integrable (fun x => ∑ i : Fin n, g i x) volume :=
      integrable_finsetSum _ (fun i _ => (g i).integrable)
    have hm : (∫ x, ∑ i : Fin n, g i x ∂volume) ≤ ∫ x, upper x ∂volume := by
      apply integral_mono hgi hi
      intro x
      by_cases hx : x ∈ K
      · rw [show upper x = 1 from indicator_of_mem hx _]
        exact hle x
      · rw [show upper x = 0 from indicator_of_notMem hx _]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro i _
        by_contra hgi
        exact hx (hball _ (hc i) (hp_supp i hgi))
    rw [show (∫ x, upper x ∂volume) = volume.real K from integral_indicator_one hKm] at hm
    exact (integral_finsetSum _ (fun i _ => (g i).integrable)).symm.le.trans hm
  choose test htest hfactor using
    fun i : Fin n => exists_unit_bump_factor (g := g i) hr (hp₀ i) (hp_supp i)
  have ht (i : Fin n) : tsupport (test i : Point 2 → ℝ) ⊆ K :=
    (closure_minimal (htest i).support Metric.isClosed_closedBall).trans (hball _ (hc i))
  let bump (i : Fin n) : Probe m := ⟨test i, (htest i).hasCompactSupport, fun x hx => by
    by_contra hn
    exact (not_lt_of_ge hx) (hKpos x (ht i (subset_tsupport _ hn)))⟩
  refine ⟨⟨n, center, bump, w, hc, htest, ht, hw₀, ?_, ?_, hwle⟩⟩
  · intro x
    simpa only [w, bump, hfactor] using hle x
  · intro x hx
    simpa only [w, bump, hfactor] using heq x hx

namespace ProbePartition

variable {f : Probe m} {K : Set (Point 2)} {r : ℝ} (P : ProbePartition f K r)

/-- Evaluating the probe at each center determines the coefficient of its unit bump. -/
def coefficient (j : Fin P.size) : ℝ := f.val (P.center j) * P.weight j

/-- The linear combination of the unit bumps in the finite partition. -/
def approximationTest : RealTest := ∑ j, P.coefficient j • (P.bump j).val

theorem approximationTest_apply (x : Point 2) :
    P.approximationTest x = ∑ j, P.coefficient j * (P.bump j).val x := by
  simp only [approximationTest, sum_apply, smul_apply, smul_eq_mul]

theorem approximationTest_tsupport (hK : IsClosed K) :
    tsupport (P.approximationTest : Point 2 → ℝ) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra h
  apply hx
  rw [P.approximationTest_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hb : (P.bump j).val x = 0 := by
    by_contra hbx
    exact h (P.bump_tsupport j (subset_tsupport _ hbx))
  rw [hb, mul_zero]

/-- The approximating linear combination is itself a positive-side probe. -/
def approximation (hK : IsCompact K) : Probe m :=
  ⟨P.approximationTest,
    hK.of_isClosed_subset (isClosed_tsupport _) (P.approximationTest_tsupport hK.isClosed),
    fun x hx => by
      rw [P.approximationTest_apply]
      exact Finset.sum_eq_zero fun j _ => by rw [(P.bump j).property.2 x hx, mul_zero]⟩

theorem sum_abs_coefficient_le {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ j, |f.val (P.center j)| ≤ M) :
    ∑ j, |P.coefficient j| ≤ M * (volume : Measure (Point 2)).real K := by
  calc
    _ = ∑ j, |f.val (P.center j)| * P.weight j := by
      simp only [coefficient, abs_mul, abs_of_nonneg (P.weight_nonneg _)]
    _ ≤ ∑ j, M * P.weight j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hM j) (P.weight_nonneg j)
    _ = M * ∑ j, P.weight j := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left P.sum_weight_le hM₀

/-- The finite bump approximation is controlled by the probe's oscillation on the balls. -/
theorem approximation_error_le {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ j x, x ∈ Metric.closedBall (P.center j) r →
      |f.val (P.center j) - f.val x| ≤ ε) (x : Point 2) :
    |P.approximationTest x - f.val x| ≤ ε := by
  let q (j : Fin P.size) := P.weight j * (P.bump j).val x
  have hq (j : Fin P.size) : 0 ≤ q j :=
    mul_nonneg (P.weight_nonneg j) ((P.unit_bump j).nonneg x)
  have hsum : f.val x * (∑ j, q j) = f.val x := by
    by_cases hx : x ∈ tsupport (f.val : Point 2 → ℝ)
    · rw [show (∑ j, q j) = 1 from P.sum_eq_one x hx, mul_one]
    · have hzero : f.val x = 0 := by
        by_contra h
        exact hx (subset_tsupport _ h)
      rw [hzero, zero_mul]
  have heq : P.approximationTest x - f.val x =
      ∑ j, (f.val (P.center j) - f.val x) * q j := by
    calc
      _ = (∑ j, f.val (P.center j) * q j) - f.val x := by
        simp only [P.approximationTest_apply, coefficient, q, mul_assoc]
      _ = _ := by simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  rw [heq]
  calc
    _ ≤ ∑ j, |(f.val (P.center j) - f.val x) * q j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ε * q j := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : x ∈ Metric.closedBall (P.center j) r
      · rw [abs_mul, abs_of_nonneg (hq j)]
        exact mul_le_mul_of_nonneg_right (hosc j x h) (hq j)
      · have hb : (P.bump j).val x = 0 := by
          by_contra hbx
          exact h ((P.unit_bump j).support hbx)
        simp [q, hb]
    _ = ε * ∑ j, q j := by rw [Finset.mul_sum]
    _ ≤ ε := by simpa using mul_le_mul_of_nonneg_left (P.sum_le_one x) hε

end ProbePartition

/-- On a fixed compact neighborhood, the approximating linear combinations converge uniformly
as the common support radius tends to zero. -/
theorem exists_uniform_approximation_radius (f : Probe m) {K : Set (Point 2)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {r : ℝ}, 0 < r → r < δ →
      (∀ x ∈ tsupport (f.val : Point 2 → ℝ), Metric.closedBall x r ⊆ K) →
      ∀ P : ProbePartition f K r, ∀ x, |P.approximationTest x - f.val x| ≤ ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous f.val.continuous.continuousOn) ε hε
  refine ⟨δ, hδ, fun {r} hr hrδ hball P x => ?_⟩
  apply P.approximation_error_le hε.le _ x
  intro j y hy
  have hk := hball _ (P.center_mem j)
  have hc := hk (Metric.mem_closedBall_self hr.le)
  have hd := (Metric.mem_closedBall.mp hy).trans_lt hrδ
  rw [← Real.dist_eq]
  exact (hmod _ hc _ (hk hy) (by rwa [dist_comm])).le

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
