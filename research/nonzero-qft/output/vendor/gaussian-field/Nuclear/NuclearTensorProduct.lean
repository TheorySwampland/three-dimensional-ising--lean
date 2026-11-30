module

/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Nuclear Tensor Product via Köthe Sequence Spaces

Defines `RapidDecaySeq`, the Köthe sequence space s(ℕ) of rapidly decreasing
sequences, and proves it is a nuclear Fréchet space. Then defines
`NuclearTensorProduct E₁ E₂` as `RapidDecaySeq` (via Cantor pairing),
providing a `DyninMityaginSpace` instance for tensor products of nuclear spaces.

## Main definitions

- `RapidDecaySeq` — rapidly decreasing sequences on ℕ
- `rapidDecaySeminorm k` — the k-th seminorm: `∑ₘ |aₘ| (1+m)^k`
- `NuclearTensorProduct E₁ E₂` — tensor product of nuclear spaces

## Mathematical background

Every nuclear Fréchet space with a Schauder basis is isomorphic to a
Köthe sequence space s(ℕ) with rapidly decreasing weights (Dynin-Mityagin).
The tensor product s(ℕ) ⊗̂ s(ℕ) ≅ s(ℕ²) ≅ s(ℕ) via Cantor pairing.

## References

- Dynin, Mityagin, "Criterion for nuclearity in terms of approximative dimension"
- Gel'fand-Vilenkin, "Generalized Functions" Vol. 4
-/

public import Nuclear.DyninMityagin
public import Nuclear.NuclearSpace
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

noncomputable section

namespace GaussianField

/-! ## Rapidly Decreasing Sequences -/

/-- A rapidly decreasing sequence: `val : ℕ → ℝ` such that
`∑ₘ |val m| · (1 + m)^k` converges for all `k : ℕ`. -/
structure RapidDecaySeq where
  val : ℕ → ℝ
  rapid_decay : ∀ k : ℕ, Summable (fun m => |val m| * (1 + (m : ℝ)) ^ k)

namespace RapidDecaySeq

@[ext]
theorem ext {a b : RapidDecaySeq} (h : ∀ m, a.val m = b.val m) : a = b := by
  cases a; cases b; congr 1; exact funext h

/-! ### Weight function lemmas -/

theorem weight_pos (m : ℕ) (k : ℕ) : (0 : ℝ) < (1 + (m : ℝ)) ^ k := by positivity

theorem weight_nonneg (m : ℕ) (k : ℕ) : (0 : ℝ) ≤ (1 + (m : ℝ)) ^ k :=
  le_of_lt (weight_pos m k)

/-! ### Algebraic structure -/

instance instZero : Zero RapidDecaySeq where
  zero := ⟨0, fun k => by simp [summable_zero]⟩

@[simp] theorem zero_val (m : ℕ) : (0 : RapidDecaySeq).val m = 0 := rfl

instance instAdd : Add RapidDecaySeq where
  add a b := ⟨a.val + b.val, fun k => by
    apply Summable.of_nonneg_of_le
    · intro m; exact mul_nonneg (abs_nonneg _) (weight_nonneg m k)
    · intro m; simp only [Pi.add_apply]
      calc |a.val m + b.val m| * (1 + ↑m) ^ k
          ≤ (|a.val m| + |b.val m|) * (1 + ↑m) ^ k :=
            mul_le_mul_of_nonneg_right (abs_add_le _ _) (weight_nonneg m k)
        _ = |a.val m| * (1 + ↑m) ^ k + |b.val m| * (1 + ↑m) ^ k := add_mul _ _ _
    · exact (a.rapid_decay k).add (b.rapid_decay k)⟩

@[simp] theorem add_val (a b : RapidDecaySeq) (m : ℕ) :
    (a + b).val m = a.val m + b.val m := rfl

instance instNeg : Neg RapidDecaySeq where
  neg a := ⟨fun m => -a.val m, fun k => by
    simp only [abs_neg]; exact a.rapid_decay k⟩

@[simp] theorem neg_val (a : RapidDecaySeq) (m : ℕ) : (-a).val m = -a.val m := rfl

instance instSMul : SMul ℝ RapidDecaySeq where
  smul r a := ⟨fun m => r * a.val m, fun k => by
    have h : (fun m => |r * a.val m| * (1 + (m : ℝ)) ^ k) =
             fun m => |r| * (|a.val m| * (1 + (m : ℝ)) ^ k) := by
      ext m; rw [abs_mul, mul_assoc]
    rw [h]
    exact (a.rapid_decay k).const_smul |r|⟩

@[simp] theorem smul_val (r : ℝ) (a : RapidDecaySeq) (m : ℕ) :
    (r • a).val m = r * a.val m := rfl

instance instAddCommGroup : AddCommGroup RapidDecaySeq where
  add_assoc a b c := ext fun m => add_assoc _ _ _
  zero_add a := ext fun m => zero_add _
  add_zero a := ext fun m => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext fun m => neg_add_cancel _
  add_comm a b := ext fun m => add_comm _ _

instance instModule : Module ℝ RapidDecaySeq where
  one_smul _ := ext fun _ => one_mul _
  mul_smul _ _ _ := ext fun _ => mul_assoc _ _ _
  smul_zero _ := ext fun _ => mul_zero _
  smul_add _ _ _ := ext fun _ => mul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_mul _ _ _
  zero_smul _ := ext fun _ => zero_mul _

/-! ### Seminorm family -/

/-- The k-th seminorm on rapid decay sequences: `∑ₘ |aₘ| · (1+m)^k`. -/
def rapidDecaySeminorm (k : ℕ) : Seminorm ℝ RapidDecaySeq where
  toFun a := ∑' m, |a.val m| * (1 + (m : ℝ)) ^ k
  map_zero' := by simp [zero_val, tsum_zero]
  add_le' a b := by
    calc ∑' m, |(a + b).val m| * (1 + ↑m) ^ k
        ≤ ∑' m, (|a.val m| * (1 + ↑m) ^ k + |b.val m| * (1 + ↑m) ^ k) := by
          exact ((a + b).rapid_decay k).tsum_le_tsum
            (fun m => by simp only [add_val]
                         calc |a.val m + b.val m| * (1 + ↑m) ^ k
                             ≤ (|a.val m| + |b.val m|) * (1 + ↑m) ^ k :=
                               mul_le_mul_of_nonneg_right (abs_add_le _ _) (weight_nonneg m k)
                           _ = _ := add_mul _ _ _)
            ((a.rapid_decay k).add (b.rapid_decay k))
      _ = ∑' m, |a.val m| * (1 + ↑m) ^ k + ∑' m, |b.val m| * (1 + ↑m) ^ k :=
          (a.rapid_decay k).tsum_add (b.rapid_decay k)
  neg' a := by
    congr 1; ext m; rw [neg_val, abs_neg]
  smul' r a := by
    show ∑' m, |r * a.val m| * (1 + ↑m) ^ k = ‖r‖ * ∑' m, |a.val m| * (1 + ↑m) ^ k
    simp_rw [abs_mul, Real.norm_eq_abs, mul_assoc]
    exact tsum_mul_left

/-! ### Topology from seminorms -/

instance instTopologicalSpace : TopologicalSpace RapidDecaySeq :=
  (SeminormFamily.moduleFilterBasis (𝕜 := ℝ) rapidDecaySeminorm).topology

theorem rapidDecay_withSeminorms :
    WithSeminorms (rapidDecaySeminorm : ℕ → Seminorm ℝ RapidDecaySeq) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup RapidDecaySeq :=
  rapidDecay_withSeminorms.topologicalAddGroup

instance instContinuousSMul : ContinuousSMul ℝ RapidDecaySeq :=
  rapidDecay_withSeminorms.continuousSMul

/-- `RapidDecaySeq` is complete with respect to the right uniform structure
induced by its topological add group structure.

**Proof outline.** Given a Cauchy sequence `u : ℕ → RapidDecaySeq`:
1. Each coordinate `m ↦ (u n).val m` is Cauchy in ℝ (bounded by seminorm 0),
   hence converges to some `a m`.
2. The sequence `u` is eventually bounded in each seminorm (Cauchy property),
   so `a` inherits rapid decay: `∑ |a m| (1+m)^k ≤ B`.
3. Convergence `u n → a` in the seminorm topology follows from passing
   the Cauchy bounds through limits of partial sums. -/
-- Helper: coordinate projection is bounded by seminorm 0
private theorem coord_le_seminorm0 (a : RapidDecaySeq) (m : ℕ) :
    |a.val m| ≤ rapidDecaySeminorm 0 a := by
  show |a.val m| ≤ ∑' n, |a.val n| * (1 + (n : ℝ)) ^ 0
  calc |a.val m|
      = |a.val m| * (1 + (m : ℝ)) ^ 0 := by simp [pow_zero]
    _ ≤ ∑' n, |a.val n| * (1 + (n : ℝ)) ^ 0 :=
        (a.rapid_decay 0).le_tsum m
          (fun j _ => mul_nonneg (abs_nonneg _) (weight_nonneg j 0))

-- Helper: finite sum of weighted coords ≤ seminorm
private theorem finset_sum_le_seminorm (a : RapidDecaySeq) (k : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, |a.val m| * (1 + (m : ℝ)) ^ k ≤ rapidDecaySeminorm k a :=
  (a.rapid_decay k).sum_le_tsum s (fun m _ => mul_nonneg (abs_nonneg _) (weight_nonneg m k))

-- Helper: Cauchy condition for seminorms. From CauchySeq in the seminorm topology,
-- extract: for each k and ε > 0, ∃ N, ∀ n m ≥ N, seminorm k (u n - u m) < ε.
private theorem cauchySeq_seminorm_bound
    (u : ℕ → RapidDecaySeq)
    (hu : @CauchySeq RapidDecaySeq ℕ
      (IsTopologicalAddGroup.rightUniformSpace RapidDecaySeq) _ u)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n m, N ≤ n → N ≤ m → rapidDecaySeminorm k (u n - u m) < ε := by
  letI : UniformSpace RapidDecaySeq := IsTopologicalAddGroup.rightUniformSpace RapidDecaySeq
  -- The Cauchy condition says differences u n - u m are eventually in any nhds 0 set.
  -- We use the additive Cauchy characterization via entourages.
  -- The set {(x,y) | seminorm k (x - y) < ε} is an entourage because
  -- the uniformity = comap (fun p => p.2 - p.1) (nhds 0) for the right uniform structure,
  -- and {x | seminorm k x < ε} is a neighborhood of 0.
  have h_ent : {p : RapidDecaySeq × RapidDecaySeq | rapidDecaySeminorm k (p.1 - p.2) < ε} ∈
      uniformity RapidDecaySeq := by
    -- Rewrite using the right uniform structure definition
    show {p : RapidDecaySeq × RapidDecaySeq | rapidDecaySeminorm k (p.1 - p.2) < ε} ∈
      uniformity RapidDecaySeq
    rw [show uniformity RapidDecaySeq = Filter.comap (fun p : RapidDecaySeq × RapidDecaySeq =>
        p.2 - p.1) (nhds 0) from rfl]
    apply Filter.mem_comap.mpr
    refine ⟨{x | rapidDecaySeminorm k x < ε}, ?_, ?_⟩
    · -- {x | seminorm k x < ε} ∈ nhds 0
      have h0 : rapidDecaySeminorm k 0 = 0 := map_zero _
      have : {x | rapidDecaySeminorm k x < ε} ∈ nhds (0 : RapidDecaySeq) :=
        (rapidDecay_withSeminorms.continuous_seminorm k).continuousAt.preimage_mem_nhds
          (by rw [h0]; exact Iio_mem_nhds hε)
      exact this
    · intro ⟨a, b⟩ (hx : rapidDecaySeminorm k (b - a) < ε)
      show rapidDecaySeminorm k (a - b) < ε
      rwa [show a - b = -(b - a) from (neg_sub b a).symm, map_neg_eq_map]
  exact hu.mem_entourage h_ent

instance instCompleteSpace :
    @CompleteSpace RapidDecaySeq (IsTopologicalAddGroup.rightUniformSpace RapidDecaySeq) := by
  letI : UniformSpace RapidDecaySeq := IsTopologicalAddGroup.rightUniformSpace RapidDecaySeq
  haveI : IsUniformAddGroup RapidDecaySeq := isUniformAddGroup_of_addCommGroup
  haveI : (nhds (0 : RapidDecaySeq)).IsCountablyGenerated := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf rapidDecaySeminorm).1
      rapidDecay_withSeminorms]
    exact Filter.iInf.isCountablyGenerated _
  haveI : (uniformity RapidDecaySeq).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  -- Step 1: Extract Cauchy condition for seminorms
  have hcauchy : ∀ k ε, 0 < ε → ∃ N, ∀ n m, N ≤ n → N ≤ m →
      rapidDecaySeminorm k (u n - u m) < ε :=
    fun k ε hε => cauchySeq_seminorm_bound u hu k ε hε
  -- Step 2: Each coordinate sequence is Cauchy in ℝ, hence convergent
  have coord_cauchy : ∀ m, CauchySeq (fun n => (u n).val m) := by
    intro m
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy 0 ε hε
    exact ⟨N, fun n hn => by
      rw [Real.dist_eq]
      calc |((u n).val m - (u N).val m)|
          = |(u n - u N).val m| := by
            show _ = |((u n) + (-(u N))).val m|; simp [add_val, neg_val, sub_eq_add_neg]
        _ ≤ rapidDecaySeminorm 0 (u n - u N) := coord_le_seminorm0 _ m
        _ < ε := hN n N hn le_rfl⟩
  -- Get the pointwise limit
  choose a ha using fun m => cauchySeq_tendsto_of_complete (coord_cauchy m)
  -- Step 3: Show `a` has rapid decay
  -- From Cauchy: for each k, ∃ bound B such that all seminorm k (u n) ≤ B
  have seminorm_bound : ∀ k, ∃ B, ∀ n, rapidDecaySeminorm k (u n) ≤ B := by
    intro k
    obtain ⟨N, hN⟩ := hcauchy k 1 one_pos
    -- For n ≥ N, seminorm k (u n) ≤ seminorm k (u N) + 1 by triangle inequality
    -- For n < N, we can take the max
    have h_large : ∀ n, N ≤ n → rapidDecaySeminorm k (u n) ≤
        rapidDecaySeminorm k (u N) + 1 := by
      intro n hn
      calc rapidDecaySeminorm k (u n)
          = rapidDecaySeminorm k ((u n - u N) + u N) := by rw [sub_add_cancel]
        _ ≤ rapidDecaySeminorm k (u n - u N) + rapidDecaySeminorm k (u N) :=
            map_add_le_add _ _ _
        _ ≤ 1 + rapidDecaySeminorm k (u N) := by
            linarith [hN n N hn le_rfl]
        _ = rapidDecaySeminorm k (u N) + 1 := by ring
    -- Take the max of all values
    let B := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        (fun n => rapidDecaySeminorm k (u n)) ⊔ (rapidDecaySeminorm k (u N) + 1)
    refine ⟨B, fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact le_sup_of_le_right (h_large n hn)
    · push Not at hn
      apply le_sup_of_le_left
      exact Finset.le_sup' (fun i => rapidDecaySeminorm k (u i))
        (Finset.mem_range.mpr (by omega))
  -- Now show a has rapid decay: for each k, ∑ |a m| * (1+m)^k converges
  -- Key: for any finite s, ∑_{m∈s} |a m| * (1+m)^k ≤ B
  -- because ∑_{m∈s} |a m| * (1+m)^k = lim_n ∑_{m∈s} |(u n).val m| * (1+m)^k ≤ B
  have a_rapid : ∀ k, Summable (fun m => |a m| * (1 + (m : ℝ)) ^ k) := by
    intro k
    obtain ⟨B, hB⟩ := seminorm_bound k
    apply summable_of_sum_le (fun m => mul_nonneg (abs_nonneg _) (weight_nonneg m k))
    intro s
    -- ∑_{m∈s} |a m| * w m = lim_n ∑_{m∈s} |(u n).val m| * w m
    -- For each finite m, (u n).val m → a m, so |(u n).val m| → |a m|
    -- Hence the finite sum converges
    have h_sum_lim : Filter.Tendsto
        (fun n => ∑ m ∈ s, |(u n).val m| * (1 + (m : ℝ)) ^ k)
        Filter.atTop (nhds (∑ m ∈ s, |a m| * (1 + (m : ℝ)) ^ k)) := by
      apply tendsto_finsetSum
      intro m _
      exact (Filter.Tendsto.abs (ha m)).mul tendsto_const_nhds
    -- Each partial sum ≤ seminorm k (u n) ≤ B
    have h_sum_le : ∀ n, ∑ m ∈ s, |(u n).val m| * (1 + (m : ℝ)) ^ k ≤ B := by
      intro n
      exact le_trans (finset_sum_le_seminorm (u n) k s) (hB n)
    exact le_of_tendsto h_sum_lim (Filter.Eventually.of_forall h_sum_le)
  -- Construct the limit element
  let L : RapidDecaySeq := ⟨a, a_rapid⟩
  -- Step 4: Show u n → L in the seminorm topology
  refine ⟨L, ?_⟩
  rw [rapidDecay_withSeminorms.tendsto_nhds_atTop u L]
  intro k ε hε
  obtain ⟨N, hN⟩ := hcauchy k (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  -- Need: rapidDecaySeminorm k (u n - L) < ε
  -- i.e., ∑' m, |(u n).val m - a m| * (1+m)^k < ε
  -- For any finite s:
  -- ∑_{m∈s} |(u n).val m - a m| * w m
  --   = lim_j ∑_{m∈s} |(u n).val m - (u j).val m| * w m   (since (u j).val m → a m)
  --   ≤ lim_j rapidDecaySeminorm k (u n - u j)             (finite sum ≤ seminorm)
  --   But for j ≥ N, rapidDecaySeminorm k (u n - u j) < ε/2
  --   So ∑_{m∈s} |(u n).val m - a m| * w m ≤ ε/2
  -- By tsum_le_of_sum_le (taking sup over all s), ∑' m ≤ ε/2 < ε
  show rapidDecaySeminorm k (u n - L) < ε
  -- Rewrite the seminorm as a tsum of |(u n).val m - a m| * weight
  have h_eq : rapidDecaySeminorm k (u n - L) =
      ∑' m, |(u n).val m - a m| * (1 + (m : ℝ)) ^ k := by
    show ∑' m, |(u n - L).val m| * (1 + (m : ℝ)) ^ k = _
    simp only [sub_eq_add_neg, add_val, neg_val, L]
  rw [h_eq]
  -- Show the tsum ≤ ε/2
  suffices h : ∑' m, |(u n).val m - a m| * (1 + (m : ℝ)) ^ k ≤ ε / 2 by linarith
  apply Real.tsum_le_of_sum_le (fun m => mul_nonneg (abs_nonneg _) (weight_nonneg m k))
  intro s
  -- For each finite s, the partial sum ≤ ε/2
  -- ∑_{m∈s} |(u n).val m - a m| * w m = lim_j ∑_{m∈s} |(u n).val m - (u j).val m| * w m
  have h_lim : Filter.Tendsto
      (fun j => ∑ m ∈ s, |(u n).val m - (u j).val m| * (1 + (m : ℝ)) ^ k)
      Filter.atTop (nhds (∑ m ∈ s, |(u n).val m - a m| * (1 + (m : ℝ)) ^ k)) := by
    apply tendsto_finsetSum
    intro m _
    exact ((tendsto_const_nhds.sub (ha m)).abs).mul tendsto_const_nhds
  apply le_of_tendsto h_lim
  rw [Filter.eventually_atTop]
  refine ⟨N, fun j hj => ?_⟩
  calc ∑ m ∈ s, |(u n).val m - (u j).val m| * (1 + (m : ℝ)) ^ k
      = ∑ m ∈ s, |(u n - u j).val m| * (1 + (m : ℝ)) ^ k := by
        simp only [sub_eq_add_neg, add_val, neg_val]
    _ ≤ rapidDecaySeminorm k (u n - u j) := finset_sum_le_seminorm (u n - u j) k s
    _ ≤ ε / 2 := le_of_lt (hN n j hn hj)

/-! ### Standard basis and coefficients -/

/-- The m-th standard basis vector: 1 at position m, 0 elsewhere. -/
def basisVec (m : ℕ) : RapidDecaySeq where
  val n := if n = m then 1 else 0
  rapid_decay k := by
    apply summable_of_ne_finset_zero (s := {m})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [hn]

@[simp] theorem basisVec_val_self (m : ℕ) : (basisVec m).val m = 1 := by
  simp [basisVec]

@[simp] theorem basisVec_val_ne {m n : ℕ} (h : n ≠ m) : (basisVec m).val n = 0 := by
  simp [basisVec, h]

/-- Seminorm of a basis vector is exactly `(1 + m)^k`. -/
theorem rapidDecaySeminorm_basisVec (k m : ℕ) :
    rapidDecaySeminorm k (basisVec m) = (1 + (m : ℝ)) ^ k := by
  show ∑' n, |(basisVec m).val n| * (1 + (n : ℝ)) ^ k = (1 + (m : ℝ)) ^ k
  rw [tsum_eq_single m]
  · simp [basisVec]
  · intro n hn; simp [basisVec, hn]

/-- The m-th coefficient linear map: extracts coordinate m. -/
def coeffLM (m : ℕ) : RapidDecaySeq →ₗ[ℝ] ℝ where
  toFun a := a.val m
  map_add' a b := rfl
  map_smul' r a := by simp [smul_eq_mul]

/-- The m-th coefficient as a continuous linear map.

Continuity follows from `|a.val m| ≤ rapidDecaySeminorm 0 a`:
the coordinate projection is bounded by the 0-th seminorm. -/
def coeffCLM (m : ℕ) : RapidDecaySeq →L[ℝ] ℝ where
  toLinearMap := coeffLM m
  cont := by
    apply WithSeminorms.continuous_of_isBounded rapidDecay_withSeminorms (norm_withSeminorms ℝ ℝ)
    intro _
    refine ⟨{0}, 1, ?_⟩
    intro a
    simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul,
      coe_normSeminorm, coeffLM, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
    change |a.val m| ≤ ∑' n, |a.val n| * (1 + (n : ℝ)) ^ 0
    calc |a.val m|
        = |a.val m| * (1 + (m : ℝ)) ^ 0 := by simp [pow_zero]
      _ ≤ ∑' n, |a.val n| * (1 + (n : ℝ)) ^ 0 :=
          (a.rapid_decay 0).le_tsum m
            (fun j _ => mul_nonneg (abs_nonneg _) (weight_nonneg j 0))

/-! ### DyninMityaginSpace instance -/

/-- The partial sums `∑_{m∈s} a.val(m) • basisVec(m)` converge to `a`.

For each seminorm `k` and `ε > 0`, the error `∑_{n ∉ s} |aₙ| · (1+n)^k` is the tail
of the convergent series `a.rapid_decay k`, hence eventually less than `ε`. -/
private theorem sum_smul_basisVec_val (a : RapidDecaySeq) (s : Finset ℕ) (n : ℕ) :
    (∑ m ∈ s, a.val m • basisVec m).val n = if n ∈ s then a.val n else 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert m _ hm ih =>
    rw [Finset.sum_insert hm, add_val, ih]
    simp only [smul_val, basisVec, mul_ite, mul_one, mul_zero, Finset.mem_insert]
    by_cases h : n = m
    · subst h; simp [show n ∉ _ from hm]
    · simp [h]

theorem hasSum_basisVec (a : RapidDecaySeq) :
    HasSum (fun m => a.val m • basisVec m) a := by
  rw [HasSum, (rapidDecay_withSeminorms.tendsto_nhds _ a)]
  intro k ε hε
  simp only [SummationFilter.unconditional_filter]
  -- g n = |a.val n| * (1+n)^k is summable with nonneg terms
  set g : ℕ → ℝ := fun n => |a.val n| * (1 + (n : ℝ)) ^ k with hg_def
  have hg_nn : ∀ n, 0 ≤ g n := fun n => mul_nonneg (abs_nonneg _) (weight_nonneg n k)
  have hg_sum : Summable g := a.rapid_decay k
  -- Partial sums of g converge to tsum g; extract eventual bound
  have hgHS := hg_sum.hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at hgHS
  have h_ev := (tendsto_order.mp hgHS).1 _ (sub_lt_self (∑' n, g n) hε)
  rw [Filter.eventually_atTop] at h_ev ⊢
  obtain ⟨s₀, hs₀⟩ := h_ev
  exact ⟨s₀, fun s hss => by
    have h_partial := hs₀ s hss
    -- Error terms: |error.val n| * (1+n)^k = if n ∈ s then 0 else g n
    have h_err_terms : ∀ n,
        |((∑ m ∈ s, a.val m • basisVec m) - a).val n| * (1 + ↑n) ^ k =
        if n ∈ s then 0 else g n := by
      intro n
      simp only [sub_eq_add_neg, add_val, neg_val, sum_smul_basisVec_val]
      split <;> simp [g, abs_neg]
    -- Show seminorm < ε
    show (rapidDecaySeminorm k) ((∑ m ∈ s, a.val m • basisVec m) - a) < ε
    change ∑' n, |((∑ m ∈ s, a.val m • basisVec m) - a).val n| * (1 + ↑n) ^ k < ε
    simp_rw [h_err_terms]
    -- ∑' n, (if n ∈ s then 0 else g n) = ∑' n, g n - ∑ n ∈ s, g n < ε
    have h_compl_summable : Summable (fun n => if (n ∈ s) then (0 : ℝ) else g n) :=
      Summable.of_nonneg_of_le
        (fun n => by split <;> simp [hg_nn])
        (fun n => by split <;> simp [hg_nn])
        hg_sum
    have h_fin_summable : Summable (fun n => if (n ∈ s) then g n else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := s) (fun n hn => if_neg hn)
    have h_split : ∑' n, g n =
        ∑' n, (if (n ∈ s) then g n else (0 : ℝ)) +
        ∑' n, (if (n ∈ s) then (0 : ℝ) else g n) := by
      rw [← h_fin_summable.tsum_add h_compl_summable]
      congr 1; ext n; split <;> simp
    have h_fin_eq : ∑' n, (if (n ∈ s) then g n else (0 : ℝ)) = ∑ n ∈ s, g n := by
      rw [tsum_eq_sum (fun n hn => if_neg hn)]
      exact Finset.sum_congr rfl (fun n hn => if_pos hn)
    linarith⟩

theorem rapidDecay_expansion (φ : RapidDecaySeq →L[ℝ] ℝ) (a : RapidDecaySeq) :
    φ a = ∑' m, (a.val m) * φ (basisVec m) := by
  have h : HasSum (fun m => φ (a.val m • basisVec m)) (φ a) :=
    (hasSum_basisVec a).mapL φ
  have h' : HasSum (fun m => a.val m * φ (basisVec m)) (φ a) := by
    convert h using 1; ext m; simp [map_smul, smul_eq_mul]
  exact h'.tsum_eq.symm

/-- `RapidDecaySeq` is T1: if `a ≠ 0`, the 0-th seminorm `∑ |a_m| > 0`. -/
instance rapidDecay_t1Space : T1Space RapidDecaySeq :=
  rapidDecay_withSeminorms.T1_of_separating fun a ha => by
    refine ⟨0, ?_⟩
    -- rapidDecaySeminorm 0 a = ∑' m, |a.val m| * 1 = ∑' m, |a.val m|
    intro h
    apply ha
    -- h : rapidDecaySeminorm 0 a = 0, i.e., ∑' m, |a.val m| * 1 = 0
    have h' : ∑' m, |a.val m| = 0 := by
      have := h; simp only [rapidDecaySeminorm, pow_zero, mul_one] at this; exact this
    -- Each |a.val m| = 0 since nonneg terms sum to 0
    have hcomp : ∀ m, a.val m = 0 := by
      intro m
      have hle : |a.val m| ≤ 0 := by
        calc |a.val m| = |a.val m| * (1 + (m : ℝ)) ^ 0 := by simp [pow_zero]
          _ ≤ ∑' n, |a.val n| * (1 + (n : ℝ)) ^ 0 :=
              (a.rapid_decay 0).le_tsum m
                (fun j _ => mul_nonneg (abs_nonneg _) (weight_nonneg j 0))
          _ = 0 := by simp [pow_zero, mul_one, h']
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    ext m; exact hcomp m

instance rapidDecay_dyninMityaginSpace : DyninMityaginSpace RapidDecaySeq where
  ι := ℕ
  p := rapidDecaySeminorm
  h_with := rapidDecay_withSeminorms
  h_countable := instCountableNat
  h_completeSpace := instCompleteSpace
  basis := basisVec
  coeff := coeffCLM
  expansion := rapidDecay_expansion
  basis_growth k := ⟨1, one_pos, k, fun m => by
    rw [rapidDecaySeminorm_basisVec]; linarith⟩
  coeff_decay k := ⟨1, one_pos, {k}, fun a m => by
    simp only [Finset.sup_singleton, coeffCLM, ContinuousLinearMap.coe_mk', coeffLM,
      LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    show |a.val m| * (1 + ↑m) ^ k ≤ ∑' n, |a.val n| * (1 + ↑n) ^ k
    exact (a.rapid_decay k).le_tsum m
      (fun j _ => mul_nonneg (abs_nonneg _) (weight_nonneg j k))⟩

instance rapidDecay_hasBiorthogonalBasis :
    DyninMityaginSpace.HasBiorthogonalBasis RapidDecaySeq where
  coeff_basis n m := by
    show (basisVec m).val n = if n = m then 1 else 0
    simp [basisVec]

/-! ### Helper lemmas for seminorm transfer -/

/-- Monotonicity of rapid-decay seminorms: for j ≤ j', seminorm j ≤ seminorm j'. -/
theorem rapidDecaySeminorm_mono {j j' : ℕ} (hjj : j ≤ j') :
    rapidDecaySeminorm j ≤ rapidDecaySeminorm j' := by
  intro a
  show ∑' m, |a.val m| * (1 + (m : ℝ)) ^ j ≤ ∑' m, |a.val m| * (1 + (m : ℝ)) ^ j'
  apply (a.rapid_decay j).tsum_le_tsum _ (a.rapid_decay j')
  intro m
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg m)) hjj

/-- The sup of rapid-decay seminorms over a finset is bounded by the seminorm
at the max index. -/
theorem finset_sup_rapidDecaySeminorm_le (s : Finset ℕ) :
    s.sup rapidDecaySeminorm ≤ rapidDecaySeminorm (s.sup id) := by
  apply Finset.sup_le
  intro j hj
  exact rapidDecaySeminorm_mono (Finset.le_sup (f := id) hj)

/-- The sup of rapid-decay seminorms evaluated at a basis vector gives
polynomial growth. -/
theorem finset_sup_rapidDecaySeminorm_basisVec_le (s : Finset ℕ) (m : ℕ) :
    (s.sup rapidDecaySeminorm) (basisVec m) ≤ (1 + (m : ℝ)) ^ (s.sup id) := by
  calc (s.sup rapidDecaySeminorm) (basisVec m)
      ≤ rapidDecaySeminorm (s.sup id) (basisVec m) :=
        finset_sup_rapidDecaySeminorm_le s (basisVec m)
    _ = (1 + (m : ℝ)) ^ (s.sup id) :=
        rapidDecaySeminorm_basisVec _ m

end RapidDecaySeq

/-! ### Transfer constructor for DyninMityaginSpace -/

/-- Transfer a `DyninMityaginSpace` structure from `RapidDecaySeq` to any space
that is continuously linearly equivalent to it. Given seminorms `p` with
`WithSeminorms p` and a CLE `equiv : E ≃L[ℝ] RapidDecaySeq`, constructs the
DyninMityaginSpace instance using `basis m := equiv.symm (basisVec m)` and
`coeff m := coeffCLM m ∘ equiv`. Countability of `ι` and completeness of `E`
(transferred from `RapidDecaySeq` via the CLE) are propagated automatically. -/
@[reducible] noncomputable def DyninMityaginSpace.ofRapidDecayEquiv
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {ι : Type} [Countable ι] (p : ι → Seminorm ℝ E) (hp : WithSeminorms p)
    (equiv : E ≃L[ℝ] RapidDecaySeq) : DyninMityaginSpace E where
  toT1Space := t1Space_of_injective_of_continuous equiv.injective equiv.continuous
  ι := ι
  p := p
  h_with := hp
  h_countable := ‹Countable ι›
  h_completeSpace := by
    -- Transfer CompleteSpace from RapidDecaySeq to E via the CLE.
    -- Set up uniform spaces on both sides from rightUniformSpace.
    letI uE : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
    haveI : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    letI uR : UniformSpace RapidDecaySeq :=
      IsTopologicalAddGroup.rightUniformSpace RapidDecaySeq
    haveI : IsUniformAddGroup RapidDecaySeq := isUniformAddGroup_of_addCommGroup
    exact (completeSpace_congr (e := equiv.toLinearEquiv.toEquiv)
      equiv.isUniformEmbedding).2 RapidDecaySeq.instCompleteSpace
  basis m := equiv.symm (RapidDecaySeq.basisVec m)
  coeff m := (RapidDecaySeq.coeffCLM m).comp equiv.toContinuousLinearMap
  expansion φ f := by
    show φ f = ∑' m, (equiv f).val m * φ (equiv.symm (RapidDecaySeq.basisVec m))
    have h := RapidDecaySeq.rapidDecay_expansion
      (φ.comp equiv.symm.toContinuousLinearMap) (equiv f)
    simp only [ContinuousLinearMap.comp_apply] at h
    rwa [show (↑equiv.symm : RapidDecaySeq →L[ℝ] E) (equiv f) = f from
      equiv.symm_apply_apply f] at h
  basis_growth i := by
    set q : Seminorm ℝ RapidDecaySeq := (p i).comp equiv.symm.toLinearMap
    have hq_cont : Continuous q :=
      (hp.continuous_seminorm i).comp equiv.symm.continuous
    obtain ⟨s_fin, C_nn, hC_nn, hle⟩ :=
      Seminorm.bound_of_continuous RapidDecaySeq.rapidDecay_withSeminorms q hq_cont
    set N := s_fin.sup id
    have hC_pos : (0 : ℝ) < C_nn := NNReal.coe_pos.mpr (bot_lt_iff_ne_bot.mpr hC_nn)
    refine ⟨(C_nn : ℝ), hC_pos, N, fun m => ?_⟩
    calc p i (equiv.symm (RapidDecaySeq.basisVec m))
        = q (RapidDecaySeq.basisVec m) := rfl
      _ ≤ C_nn • (s_fin.sup RapidDecaySeq.rapidDecaySeminorm) (RapidDecaySeq.basisVec m) :=
          hle (RapidDecaySeq.basisVec m)
      _ ≤ (C_nn : ℝ) * (1 + (m : ℝ)) ^ N := by
          simp only [NNReal.smul_def, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left
            (RapidDecaySeq.finset_sup_rapidDecaySeminorm_basisVec_le s_fin m)
            (NNReal.coe_nonneg C_nn)
  coeff_decay k := by
    set q : Seminorm ℝ E := (RapidDecaySeq.rapidDecaySeminorm k).comp equiv.toLinearMap
    have hq_cont : Continuous q :=
      (RapidDecaySeq.rapidDecay_withSeminorms.continuous_seminorm k).comp equiv.continuous
    obtain ⟨s_fin, C_nn, hC_nn, hle⟩ :=
      Seminorm.bound_of_continuous hp q hq_cont
    have hC_pos : (0 : ℝ) < C_nn := NNReal.coe_pos.mpr (bot_lt_iff_ne_bot.mpr hC_nn)
    refine ⟨(C_nn : ℝ), hC_pos, s_fin, fun f m => ?_⟩
    have h_le_tsum : |(RapidDecaySeq.coeffCLM m (equiv f))| * (1 + (m : ℝ)) ^ k ≤
        RapidDecaySeq.rapidDecaySeminorm k (equiv f) := by
      show |(equiv f).val m| * (1 + (m : ℝ)) ^ k ≤
        ∑' n, |(equiv f).val n| * (1 + (n : ℝ)) ^ k
      exact ((equiv f).rapid_decay k).le_tsum m
        (fun j _ => mul_nonneg (abs_nonneg _) (RapidDecaySeq.weight_nonneg j k))
    have h_bound : RapidDecaySeq.rapidDecaySeminorm k (equiv f) ≤
        (C_nn : ℝ) * (s_fin.sup p) f := by
      have := hle f
      simp only [smul_apply,
        NNReal.smul_def, smul_eq_mul] at this
      exact this
    show |(RapidDecaySeq.coeffCLM m (equiv f))| * (1 + (m : ℝ)) ^ k ≤
      (C_nn : ℝ) * (s_fin.sup p) f
    exact le_trans h_le_tsum h_bound

/-- `ofRapidDecayEquiv` always produces a biorthogonal DM space. -/
theorem DyninMityaginSpace.ofRapidDecayEquiv_hasBiorthogonalBasis
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {ι : Type} [Countable ι] (p : ι → Seminorm ℝ E) (hp : WithSeminorms p)
    (equiv : E ≃L[ℝ] RapidDecaySeq) :
    letI := DyninMityaginSpace.ofRapidDecayEquiv p hp equiv
    DyninMityaginSpace.HasBiorthogonalBasis E :=
  letI := DyninMityaginSpace.ofRapidDecayEquiv p hp equiv
  { coeff_basis := fun n m => by
      show RapidDecaySeq.coeffCLM n (equiv (equiv.symm (RapidDecaySeq.basisVec m))) =
        if n = m then 1 else 0
      rw [ContinuousLinearEquiv.apply_symm_apply]
      show (RapidDecaySeq.basisVec m).val n = if n = m then 1 else 0
      simp [RapidDecaySeq.basisVec, eq_comm] }

/-! ## Cantor Pairing Bound -/

/-- The Cantor pairing function is bounded by a quadratic. -/
theorem nat_pair_bound (n m : ℕ) : Nat.pair n m ≤ (n + m + 1) ^ 2 := by
  have hpair : Nat.pair n m ≤ (max n m + 1) ^ 2 :=
    Nat.le_of_lt (Nat.pair_lt_max_add_one_sq n m)
  have hmax : max n m + 1 ≤ n + m + 1 := by
    exact Nat.succ_le_succ (max_le (Nat.le_add_right n m) (Nat.le_add_left m n))
  exact hpair.trans (Nat.pow_le_pow_left hmax 2)

/-- Converse bound: each component of `Nat.unpair` is bounded by the pair index. -/
theorem nat_unpair_le (p : ℕ) : (Nat.unpair p).1 ≤ p ∧ (Nat.unpair p).2 ≤ p :=
  ⟨Nat.unpair_left_le p, Nat.unpair_right_le p⟩

end GaussianField

end
