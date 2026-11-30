module

public import NonzeroQFT.SelectionBlock
public import NonzeroQFT.Tile
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! Summing square-integrable spin blocks over a partition into translated probe tiles. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology

private theorem memLp_lpNorm_le_of_pointwise_tendsto_finset
    {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} {F : Finset ι → α → ℝ} {f : α → ℝ} {D : ℝ}
    (hf : Measurable f)
    (hlim : ∀ x, Tendsto (fun s => F s x) atTop (𝓝 (f x)))
    (hmem : ∀ s, MemLp (F s) 2 μ)
    (hbound : ∀ s, lpNorm (F s) 2 μ ≤ D) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ D := by
  classical
  have hD : 0 ≤ D := lpNorm_nonneg.trans (hbound ∅)
  have hnorm : eLpNorm f 2 μ ≤ ENNReal.ofReal D := by
    refine Lp.eLpNorm_le_of_ae_tendsto
      (Eventually.of_forall fun s => ?_) (fun s => (hmem s).aestronglyMeasurable)
      hf.aestronglyMeasurable (Eventually.of_forall hlim)
    rw [← ofReal_lpNorm (hmem s)]
    exact ENNReal.ofReal_le_ofReal (hbound s)
  exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, by
    simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal hD] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm⟩

private theorem sum_cutoff_tiles (B : Finset Site) (d : Site → Site)
    (e : (Site × ↥B) ≃ Site) (he : ∀ k (y : ↥B), e (k, y) = d k + y.val)
    (F : Finset Site) (v : Site → ℝ) :
    (∑ x ∈ F, v x) = ∑ k ∈ F.image (fun x => (e.symm x).1), ∑ y ∈ B,
      if d k + y ∈ F then v (d k + y) else 0 := by
  classical
  let K := F.image (fun x => (e.symm x).1)
  calc
    (∑ x ∈ F, v x) =
        ∑ p ∈ (K ×ˢ (Finset.univ : Finset ↥B)).filter (fun p => e p ∈ F), v (e p) := by
      refine Finset.sum_bij' (fun x _ => e.symm x) (fun p _ => e p) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          e.apply_symm_apply]
        exact ⟨Finset.mem_image_of_mem _ hx, hx⟩
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro x _
        exact e.apply_symm_apply x
      · intro p _
        exact e.symm_apply_apply p
      · intro x _
        rw [e.apply_symm_apply]
    _ = ∑ p ∈ K ×ˢ (Finset.univ : Finset ↥B), if e p ∈ F then v (e p) else 0 :=
      Finset.sum_filter _ _
    _ = ∑ k ∈ K, ∑ y : ↥B, if d k + y.val ∈ F then v (d k + y.val) else 0 := by
      rw [Finset.sum_product]
      simp only [he]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_coe_sort B (fun y => if d k + y ∈ F then v (d k + y) else 0)

private theorem memLp_and_lpNorm_finite_smeared_le_of_tiling
    (ν : CriticalState) (N : ℕ) (hN : 0 < N)
    (hm : IsMagnetizationAtMesh (N : ℝ)⁻¹)
    (B : Finset Site) (hp : ∀ y ∈ B, selectionProbe.test (latticePoint (N : ℝ)⁻¹ y) = 1)
    (d : Site → Site) (e : (Site × ↥B) ≃ Site) (he : ∀ k (y : ↥B), e (k, y) = d k + y.val)
    (F : Finset Site) (w D : Site → ℝ) (hD : Summable D) (hD0 : ∀ k, 0 ≤ D k)
    (hw : ∀ x ∈ F, |w x| ≤ D ((e.symm x).1)) :
    MemLp (fun σ => ((normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3) *
      ∑ x ∈ F, w x * spinValue σ x) 2 ν.val.toMeasure ∧
    lpNorm (fun σ => ((normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3) *
      ∑ x ∈ F, w x * spinValue σ x) 2 ν.val.toMeasure ≤ ∑' k, D k := by
  let c := (normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3
  let K := F.image (fun x => (e.symm x).1)
  let w' (k y : Site) := if d k + y ∈ F then w (d k + y) else 0
  let g (k : Site) (σ : SpinConfiguration) := c * ∑ y ∈ B, w' k y * spinValue σ (d k + y)
  have hmem (k : Site) : MemLp (g k) 2 ν.val.toMeasure := by
    have hc : Continuous (g k) := continuous_const.mul (continuous_weighted_block B (d k) (w' k))
    exact hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hnorm (k : Site) : lpNorm (g k) 2 ν.val.toMeasure ≤ D k := by
    apply ν.lpNorm_translated_block N hN hm B hp (d k) (w' k) (hD0 k)
    intro y hy
    by_cases hy' : d k + y ∈ F
    · have hk : (e.symm (d k + y)).1 = k := by
        rw [← he k ⟨y, hy⟩, e.symm_apply_apply]
      simpa only [w', ite_eq_left hy', hk] using hw (d k + y) hy'
    · simpa only [w', ite_eq_right hy', abs_zero] using hD0 k
  have hEq : (fun σ => c * ∑ x ∈ F, w x * spinValue σ x) = ∑ k ∈ K, g k := by
    funext σ
    rw [Finset.sum_apply, sum_cutoff_tiles B d e he F (fun x => w x * spinValue σ x)]
    change c * (∑ k ∈ K, ∑ y ∈ B, _) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg (c * ·)
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : d k + y ∈ F <;> simp [w', hy]
  change MemLp (fun σ => c * ∑ x ∈ F, w x * spinValue σ x) 2 ν.val.toMeasure ∧
    lpNorm (fun σ => c * ∑ x ∈ F, w x * spinValue σ x) 2 ν.val.toMeasure ≤ ∑' k, D k
  rw [hEq]
  refine ⟨?_, ?_⟩
  · have hsum : (∑ k ∈ K, g k) = (fun σ => ∑ k ∈ K, g k σ) :=
      funext fun σ => Finset.sum_apply σ K g
    rw [hsum]
    exact memLp_finsetSum K fun k _ => hmem k
  · calc
      _ ≤ ∑ k ∈ K, lpNorm (g k) 2 ν.val.toMeasure :=
        lpNorm_sum_le (fun k _ => hmem k) (by norm_num)
      _ ≤ ∑ k ∈ K, D k := Finset.sum_le_sum fun k _ => hnorm k
      _ ≤ ∑' k, D k := hD.sum_le_tsum K fun k _ => hD0 k

private theorem normalizedMagnetization_tendsto_finset {ν : CriticalState} {a : ℝ}
    (hm : IsMagnetizationAtMesh a) (f : RealTest) (σ : SpinConfiguration) :
    Tendsto (fun F : Finset Site => ((normalization ν selectionProbe a)⁻¹ * a^3) *
      ∑ x ∈ F, f (latticePoint a x) * spinValue σ x) atTop
      (𝓝 (normalizedMagnetization ν selectionProbe a σ f)) := by
  let z := (normalization ν selectionProbe a)⁻¹
  have hs := (hasSum_apply (hm.1 σ) f).mul_left z
  have hs' := hs.congr_fun (g := fun x => (z * a^3) * (f (latticePoint a x) * spinValue σ x))
    fun x => by
      change _ = z * ((a^3 * spinValue σ x) * f (latticePoint a x))
      ring
  change Tendsto (fun F : Finset Site => ∑ x ∈ F, (z * a^3) *
    (f (latticePoint a x) * spinValue σ x)) atTop
    (𝓝 (z * rawMagnetization a σ f)) at hs'
  rw [normalizedMagnetization, smul_apply, smul_eq_mul]
  simpa only [← Finset.mul_sum] using hs'

/-- A finite spin sum in probe units is square integrable and its L² norm is
bounded by the sum of the tile envelopes for its coefficients. -/
theorem CriticalState.memLp_and_lpNorm_finite_smeared_le
    (ν : CriticalState) (N : ℕ) (hN : 0 < N) (hm : IsMagnetizationAtMesh (N : ℝ)⁻¹)
    (F : Finset Site) (w D : Site → ℝ) (hD : Summable D) (hD0 : ∀ k, 0 ≤ D k)
    (hw : ∀ x ∈ F, |w x| ≤ D (tileIndex N x)) :
    MemLp (fun σ => ((normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3) *
      ∑ x ∈ F, w x * spinValue σ x) 2 ν.val.toMeasure ∧
    lpNorm (fun σ => ((normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3) *
      ∑ x ∈ F, w x * spinValue σ x) 2 ν.val.toMeasure ≤ ∑' k, D k :=
  memLp_and_lpNorm_finite_smeared_le_of_tiling ν N hN hm (tileShape N)
    (fun y hy => selectionProbe_tileShape hN ⟨y, hy⟩) (tileOrigin N) (tileEquiv N)
    (tileEquiv_apply N) F w D hD hD0 hw

/-- A summable tile envelope controls the square-integrable full normalized field. -/
theorem CriticalState.memLp_normalizedMagnetization_and_lpNorm_le_of_tiling
    (ν : CriticalState) (N : ℕ) (hN : 0 < N)
    (hm : IsMagnetizationAtMesh (N : ℝ)⁻¹) (f : RealTest)
    (D : Site → ℝ) (hD : Summable D) (hD0 : ∀ k, 0 ≤ D k)
    (hw : ∀ x, |f (latticePoint (N : ℝ)⁻¹ x)| ≤ D (tileIndex N x)) :
    MemLp (fun σ => normalizedMagnetization ν selectionProbe (N : ℝ)⁻¹ σ f)
      2 ν.val.toMeasure ∧
    lpNorm (fun σ => normalizedMagnetization ν selectionProbe (N : ℝ)⁻¹ σ f)
      2 ν.val.toMeasure ≤ ∑' k, D k := by
  let a := (N : ℝ)⁻¹
  let z := (normalization ν selectionProbe a)⁻¹
  have hf : Measurable (fun σ => normalizedMagnetization ν selectionProbe a σ f) :=
    (continuous_eval_const f).measurable.comp
      ((continuous_const_smul z).measurable.comp hm.2)
  let F (B : Finset Site) (σ : SpinConfiguration) :=
    (z * a^3) * ∑ x ∈ B, f (latticePoint a x) * spinValue σ x
  have hB (B : Finset Site) := ν.memLp_and_lpNorm_finite_smeared_le N hN hm B
    (fun x => f (latticePoint a x)) D hD hD0 (fun x _ => hw x)
  exact memLp_lpNorm_le_of_pointwise_tendsto_finset (F := F) hf
    (normalizedMagnetization_tendsto_finset hm f) (fun B => (hB B).1) fun B => (hB B).2

/-- One continuous Schwartz seminorm controls the L² norms of the normalized
field evaluations uniformly over the positive reciprocal integer meshes. -/
theorem CriticalState.exists_normalizedMagnetization_L2_seminorm (ν : CriticalState) :
    ∃ q : Seminorm ℝ RealTest, Continuous q ∧ ∀ (N : ℕ), 0 < N →
      IsMagnetizationAtMesh (N : ℝ)⁻¹ → ∀ f : RealTest,
      MemLp (fun σ => normalizedMagnetization ν selectionProbe (N : ℝ)⁻¹ σ f)
        2 ν.val.toMeasure ∧
      lpNorm (fun σ => normalizedMagnetization ν selectionProbe (N : ℝ)⁻¹ σ f)
        2 ν.val.toMeasure ≤ q f := by
  obtain ⟨w, q, hw, hq, hw0, hb⟩ := exists_tile_bound
  let c : ℝ≥0 := ⟨∑' k, w k, tsum_nonneg hw0⟩
  refine ⟨c • q, ?_, ?_⟩
  · change Continuous (fun f => (c : ℝ) * q f)
    exact continuous_const.mul hq
  · intro N hN hm f
    have hq0 : 0 ≤ q f := apply_nonneg q f
    obtain ⟨hmem, hnorm⟩ := ν.memLp_normalizedMagnetization_and_lpNorm_le_of_tiling N hN hm f
      (fun k => w k * q f) (hw.mul_right (q f)) (fun k => mul_nonneg (hw0 k) hq0)
      (fun x => by simpa only [Real.norm_eq_abs] using hb N hN x f)
    refine ⟨hmem, ?_⟩
    change _ ≤ (∑' k, w k) * q f
    simpa only [hw.tsum_mul_right] using hnorm

/-- The normalized laws have second moments controlled by one continuous Schwartz seminorm
over all positive reciprocal integer meshes. -/
theorem CriticalState.exists_probeFieldLaw_secondMoment_seminorm (ν : CriticalState) :
    ∃ q : Seminorm ℝ RealTest, Continuous q ∧ ∀ (N : ℕ), 0 < N →
      IsMagnetizationAtMesh (N : ℝ)⁻¹ → ∀ f : RealTest,
      Integrable (fun ω : TemperedField => (ω f)^2)
        (probeFieldLaw ν selectionProbe (N : ℝ)⁻¹).toMeasure ∧
      (∫ ω : TemperedField, (ω f)^2 ∂(probeFieldLaw ν selectionProbe (N : ℝ)⁻¹).toMeasure) ≤
        (q f)^2 := by
  obtain ⟨q, hq, hnorm⟩ := ν.exists_normalizedMagnetization_L2_seminorm
  refine ⟨q, hq, ?_⟩
  intro N hN hm f
  obtain ⟨hmem, hbound⟩ := hnorm N hN hm f
  have hmap : Measurable (normalizedMagnetization ν selectionProbe (N : ℝ)⁻¹) :=
    (continuous_const_smul _).measurable.comp hm.2
  have heval : Continuous (fun ω : TemperedField => (ω f)^2) :=
    (continuous_eval_const f).pow 2
  rw [probeFieldLaw, ProbabilityMeasure.toMeasure_map]
  refine ⟨(integrable_map_measure heval.measurable.aestronglyMeasurable hmap.aemeasurable).2
    hmem.integrable_sq, ?_⟩
  rw [integral_map hmap.aemeasurable heval.measurable.aestronglyMeasurable]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hmem.aestronglyMeasurable] at hbound
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hbound
  rw [← Real.sqrt_eq_rpow] at hbound
  have hsquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
  rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsquare

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
