module

public import NonzeroQFT.InsertionDenseCollisionDifference
public import NonzeroQFT.InsertionDenseGram
public import NonzeroQFT.InsertionDenseSeparation
public import NonzeroQFT.InsertionDenseSupport
public import NonzeroQFT.InsertionDenseWeights
import NonzeroQFT.ContactMeasure
import NonzeroQFT.RegularityCut

/-!
# Totality of the separated point vectors

Compact positive-time probes are approximated by finite smooth partitions.
Terms centered near a within-word coincidence vanish in OS norm by dominated
convergence for the contact-free joint measure. The remaining terms can be
replaced by their point vectors uniformly on each compact separated set.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Filter MeasureTheory OsterwalderSchraderAxiom Set
open scoped Topology

variable {μ : FieldLaw} {m : FieldMirror} {M : MomentDistribution}

/-- The set of separated, strictly positive point vectors represented by a family. -/
def separatedPointWords (D : Datum μ m) (V : ∀ k, Config 2 k → Hilbert D) : Set (Hilbert D) :=
  {v | ∃ (k : ℕ) (x : Config 2 k), Function.Injective x ∧ (∀ i, 0 < m.level (x i)) ∧ v = V k x}

private theorem coefficient_partition_tendsto {k : ℕ} (f : Fin k → Probe m)
    {K : Fin k → Set (Point 2)} (hK : ∀ j, IsCompact (K j))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hball : ∀ n j x, x ∈ tsupport ((f j).val : Point 2 → ℝ) → Metric.closedBall x (r n) ⊆ K j)
    (p : ∀ n j, ProbePartition (f j) (K j) (r n)) (x : Config 2 k) :
    Tendsto (fun n => denseCoefficient (partitionProbes (p n)) (partitionCoefficient (p n)) x)
      atTop (𝓝 (∏ j, ((f j).val (x j) : ℂ))) := by
  have hone (j : Fin k) : Tendsto (fun n => (p n j).approximationTest (x j)) atTop
      (𝓝 ((f j).val (x j))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨d, hd, happrox⟩ := exists_uniform_approximation_radius (f j) (hK j) (half_pos hε)
    filter_upwards [hr₀.eventually_lt_const hd] with n hn
    rw [Real.dist_eq]
    exact (happrox (hr n) hn (hball n j) (p n j) (x j)).trans_lt (half_lt_self hε)
  have hprod := tendsto_finsetProd Finset.univ (fun j _ => hone j)
  have h := (Complex.continuous_ofReal.tendsto _).comp hprod
  convert h using 1
  · ext n
    rw [denseCoefficient_partition_eq_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [(p n j).approximationTest_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [ProbePartition.coefficient]
    ring
  · rw [Complex.ofReal_prod]

open Classical in
private theorem denseCoefficient_masked_eventually_eq {k : ℕ} {f : Fin k → Probe m}
    {K : Fin k → Set (Point 2)} {r d : ℕ → ℝ}
    (p : ∀ n j, ProbePartition (f j) (K j) (r n))
    (hsmall : Tendsto (fun n => d n + 2 * r n) atTop (𝓝 0))
    {x : Config 2 k} (hx : Function.Injective x) :
    (fun n => denseCoefficient (partitionProbes (p n))
      (fun a => if partitionCenter (p n) a ∈ separationClosed k (d n)
        then partitionCoefficient (p n) a else 0) x) =ᶠ[atTop]
    (fun n => denseCoefficient (partitionProbes (p n)) (partitionCoefficient (p n)) x) := by
  classical
  obtain ⟨b, hb, hbsep⟩ := exists_pos_mem_separationClosed hx
  filter_upwards [hsmall.eventually_le_const hb] with n hn
  unfold denseCoefficient
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  by_cases ha : partitionCenter (p n) a ∈ separationClosed k (d n)
  · rw [ite_eq_left ha]
  · rw [ite_eq_right ha, zero_mul]
    symm
    apply mul_eq_zero_of_right
    by_contra hprod
    have hnear (j : Fin k) : dist (x j) (partitionCenter (p n) a j) ≤ r n := by
      apply Metric.mem_closedBall.mp
      apply ((p n j).unit_bump (a j)).support
      intro heq
      apply hprod
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      change ((p n j).bump (a j)).val (x j) = 0 at heq
      simp [partitionProbes, heq]
    exact ha (mem_separationClosed_of_dist hbsep hn hnear)

/-- The span of the separated positive-time point vectors is dense. The only
near-collision input is the absence of joint measure on the coincidence locus. -/
theorem dense_span_separatedPointWords (D : Datum μ m) (hM : RepresentsFieldMoments μ M)
    {v : Point 2} (hv : PacketNormal m v)
    (hmeasure : ∀ n, ∃ ρ : Measure (Config 2 n), RepresentsJointMeasure M n ρ ∧
      ρ (coincidenceLocus 2 n) = 0)
    (V : ∀ k, Config 2 k → Hilbert D)
    (hV : ∀ k (x : Config 2 k), Function.Injective x → (∀ i, 0 < m.level (x i)) →
      IsPointWord D x (V k x)) :
    Dense (Submodule.span ℂ (separatedPointWords D V) : Set (Hilbert D)) := by
  classical
  let S := Submodule.span ℂ (separatedPointWords D V)
  apply dense_of_strictProbeTuple_mem_closure D hM hv S
  intro k f hf
  obtain ⟨ρ, hρ, hnull⟩ := hmeasure (k + k)
  choose K hK hpos R hR hball using fun j => exists_partition_compact_room (f j) (hf j)
  obtain ⟨R₀, hR₀, hR₀le⟩ := exists_pos_le_finite hR
  let L : Set (Config 2 k) := Set.pi univ K
  have hL : IsCompact L := isCompact_univ_pi hK
  have hLpos (x : Config 2 k) (hx : x ∈ L) (j : Fin k) : 0 < m.level (x j) :=
    hpos j _ (hx j (mem_univ j))
  let d (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have hd (n : ℕ) : 0 < d n := pow_pos (by norm_num) n
  have hd₀ : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let good (n : ℕ) : Set (Config 2 k) := L ∩ separationClosed k (d n)
  have hgood (n : ℕ) : IsCompact (good n) := hL.inter_right (isClosed_separationClosed k (d n))
  choose R₁ hR₁ hgram using fun n => exists_radius_dist_lt_of_isCompact_of_isPointWord (hgood n)
    (V := V k) (fun x hx => hLpos x hx.1)
    (fun x hx => hV k x (injective_of_mem_separationClosed (hd n) hx.2) (hLpos x hx.1)) (hd n)
  let r (n : ℕ) := min (d n) (min R₀ (R₁ n))
  have hr (n : ℕ) : 0 < r n := lt_min (hd n) (lt_min hR₀ (hR₁ n))
  have hr₀ : Tendsto r atTop (𝓝 0) := squeeze_zero (fun n => (hr n).le) (fun _ => min_le_left ..) hd₀
  have hsmall : Tendsto (fun n => d n + 2 * r n) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hd₀.add (hr₀.const_mul 2)
  have hrball (n : ℕ) (j : Fin k) (x : Point 2) (hx : x ∈ tsupport ((f j).val : Point 2 → ℝ)) :
      Metric.closedBall x (r n) ⊆ K j :=
    (Metric.closedBall_subset_closedBall ((min_le_right ..).trans ((min_le_left ..).trans (hR₀le j)))).trans
      (hball j x hx)
  let p (n : ℕ) (j : Fin k) :=
    Classical.choice (exists_probePartition (f j) (hK j) (hpos j) (hr n) (hrball n j))
  let keep (n : ℕ) (a : PartitionChoice (p n)) : Prop := partitionCenter (p n) a ∈ separationClosed k (d n)
  let c (n : ℕ) (a : PartitionChoice (p n)) := if keep n a then partitionCoefficient (p n) a else 0
  let B := ∏ j, ‖(f j).val.toBoundedContinuousFunction‖ * (volume : Measure (Point 2)).real (K j)
  have hcenter (n : ℕ) (a : PartitionChoice (p n)) : partitionCenter (p n) a ∈ L := by
    intro j _
    exact hrball n j _ ((p n j).center_mem (a j)) (Metric.mem_closedBall_self (hr n).le)
  have htarget (x : Config 2 k) (hx : x ∉ L) : (∏ j, ((f j).val (x j) : ℂ)) = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, x j ∉ K j := by
      simpa only [L, Set.mem_pi, mem_univ, true_implies, not_forall] using hx
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have hzero : (f j).val (x j) = 0 := by
      by_contra hz
      exact hj (hrball 0 j _ (subset_tsupport _ hz) (Metric.mem_closedBall_self (hr 0).le))
    simp [hzero]
  have hpoint (x : Config 2 k) (hx : Function.Injective x) :
      Tendsto (fun n => denseCoefficient (partitionProbes (p n)) (c n) x) atTop
        (𝓝 (∏ j, ((f j).val (x j) : ℂ))) :=
    (coefficient_partition_tendsto f hK hr hr₀ hrball p x).congr'
      ((denseCoefficient_masked_eventually_eq p hsmall hx).symm)
  have hApprox := tendsto_coe_denseVector_wordOfProbes D hρ hM hnull
    (fun n => partitionProbes (p n)) c f
    (C := ∏ j, ‖(f j).val.toBoundedContinuousFunction‖)
    (fun n => norm_denseCoefficient_partition_masked_le (p n) (keep n))
    hL (fun n x hx => denseCoefficient_partition_eq_zero_of_notMem (p n) (c n) hx) htarget hpoint
  let W (n : ℕ) : Hilbert D := ∑ a : PartitionChoice (p n), c n a • V k (partitionCenter (p n) a)
  have hW (n : ℕ) : W n ∈ S := by
    apply Submodule.sum_mem
    intro a _
    by_cases ha : keep n a
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨k, _, injective_of_mem_separationClosed (hd n) ha,
        hLpos _ (hcenter n a), rfl⟩
    · simp [c, ha]
  have hclose (n : ℕ) :
      ‖(denseVector D (partitionProbes (p n)) (c n) : Hilbert D) - W n‖ ≤ d n * B := by
    rw [coe_denseVector_eq_sum]
    unfold W
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a : PartitionChoice (p n), d n * ‖partitionCoefficient (p n) a‖ := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : keep n a
        · dsimp only [c]
          rw [ite_eq_left ha, ← smul_sub, norm_smul, ← dist_eq_norm, mul_comm (d n)]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact (hgram n _ ⟨hcenter n a, ha⟩ (partitionProbes (p n) a) (fun _ => r n)
            (fun _ => (min_le_right ..).trans (min_le_right ..)) (fun j => (p n j).unit_bump (a j))).le
        · simp only [c, ite_eq_right ha, zero_smul, sub_zero, norm_zero]
          positivity
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_norm_partitionCoefficient_le (p n)) (hd n).le
  have hdist : Tendsto (fun n => (denseVector D (partitionProbes (p n)) (c n) : Hilbert D) - W n)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hclose (by simpa only [zero_mul] using hd₀.mul_const B)
  have hWlim : Tendsto W atTop (𝓝 (word D (wordOfProbes f) : Hilbert D)) := by
    simpa only [sub_sub_cancel, sub_zero] using hApprox.sub hdist
  exact S.isClosed_topologicalClosure.mem_of_tendsto hWlim (Eventually.of_forall fun n =>
    S.le_topologicalClosure (hW n))

/-- The continuous separated densities provide a total choice of point vectors. -/
theorem exists_dense_separatedPointWords (D : Datum μ m) (hM : RepresentsFieldMoments μ M)
    {v : Point 2} (hv : PacketNormal m v) {K : CorrelationKernel}
    (hK : HasMeasurableSeparatedDensity M K) (hcont : HasSeparatedMomentDensity M K)
    (hmeasure : ∀ n, ∃ ρ : Measure (Config 2 n), RepresentsJointMeasure M n ρ ∧
      ρ (coincidenceLocus 2 n) = 0) :
    ∃ V : ∀ k, Config 2 k → Hilbert D,
      (∀ k (x : Config 2 k), Function.Injective x → (∀ i, 0 < m.level (x i)) →
        IsPointWord D x (V k x)) ∧
      Dense (Submodule.span ℂ (separatedPointWords D V) : Set (Hilbert D)) := by
  classical
  have hex (k : ℕ) (x : Config 2 k) (hx : Function.Injective x) (hxpos : ∀ i, 0 < m.level (x i)) :
      ∃ y, IsPointWord D x y := by
    have hsep := m.injective_reflected_append_of_level_reflect hv.level_reflect hx hxpos
    by_cases hk : k = 0
    · subst k
      exact ⟨(word D [] : Hilbert D), fun ε hε => ⟨1, one_pos, fun f _ => by
        simp [wordOfProbes, hε]⟩⟩
    · have hkpos : 0 < k + k := by omega
      have hke : Even (k + k) := ⟨k, rfl⟩
      have hKcont := (hcont (k + k) hkpos hke).1.continuousAt
        ((isOpen_setOf_injective_config 2 (k + k)).mem_nhds hsep)
      obtain ⟨y, hy, _⟩ := exists_isPointWord_of_separatedDensity D hM hK hxpos hsep hKcont
      exact ⟨y, hy⟩
  let V (k : ℕ) (x : Config 2 k) : Hilbert D :=
    if h : Function.Injective x ∧ (∀ i, 0 < m.level (x i)) then (hex k x h.1 h.2).choose else 0
  have hV (k : ℕ) (x : Config 2 k) (hx : Function.Injective x) (hxpos : ∀ i, 0 < m.level (x i)) :
      IsPointWord D x (V k x) := by
    rw [show V k x = (hex k x hx hxpos).choose by simp [V, hx, hxpos]]
    exact (hex k x hx hxpos).choose_spec
  exact ⟨V, hV, dense_span_separatedPointWords D hM hv hmeasure V hV⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
