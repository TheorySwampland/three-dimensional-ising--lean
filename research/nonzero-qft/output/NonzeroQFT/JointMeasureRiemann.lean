module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Limit
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Cubical lattice sums of continuous compactly supported functions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory Set
open scoped Topology

variable {ι κ : Type*}

private def gridSite (a : ℝ) (x : ι → κ → ℝ) : ι → κ → ℤ :=
  fun i k => ⌊x i k / a⌋

private def gridSample (a : ℝ) (z : ι → κ → ℤ) : ι → κ → ℝ :=
  fun i k => a * (z i k : ℝ)

private theorem measurable_gridSite (a : ℝ) : Measurable (gridSite (ι := ι) (κ := κ) a) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  have heval : Measurable (fun x : ι → κ → ℝ => x i k) :=
    (measurable_pi_apply k).comp (measurable_pi_apply i)
  exact Int.measurable_floor.comp (heval.div_const a)

private theorem continuous_gridSample (a : ℝ) : Continuous (gridSample (ι := ι) (κ := κ) a) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  exact continuous_const.mul (continuous_of_discreteTopology.comp
    ((continuous_apply k).comp (continuous_apply i)))

variable [Fintype ι] [Fintype κ]

private theorem norm_gridSample_sub_le {a : ℝ} (ha : 0 < a) (x : ι → κ → ℝ) :
    ‖gridSample a (gridSite a x) - x‖ ≤ a := by
  apply (pi_norm_le_iff_of_nonneg ha.le).2
  intro i
  apply (pi_norm_le_iff_of_nonneg ha.le).2
  intro k
  change ‖a * (⌊x i k / a⌋ : ℤ) - x i k‖ ≤ a
  rw [Real.norm_eq_abs, abs_le]
  have h₀ := (le_div_iff₀ ha).mp (Int.floor_le (x i k / a))
  have h₁ := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x i k / a))
  constructor <;> nlinarith only [h₀, h₁, ha]

private def gridCell (a : ℝ) (z : ι → κ → ℤ) : Set (ι → κ → ℝ) :=
  gridSite a ⁻¹' {z}

private theorem measure_gridCell {a : ℝ} (ha : 0 < a) (z : ι → κ → ℤ) :
    (volume (gridCell a z)).toReal = a ^ (Fintype.card ι * Fintype.card κ) := by
  have hcell : gridCell a z = univ.pi fun i => univ.pi fun k =>
      Ico (gridSample a z i k) (gridSample a z i k + a) := by
    ext x
    simp only [gridCell, mem_preimage, mem_singleton_iff, mem_univ_pi, funext_iff, gridSite,
      gridSample, mem_Ico, Int.floor_eq_iff, le_div_iff₀ ha, div_lt_iff₀ ha, add_mul, one_mul]
    simp only [mul_comm a]
  rw [hcell, volume_pi_pi, ENNReal.toReal_prod]
  have hlow (i : ι) : gridSample a z i ≤ fun k => gridSample a z i k + a :=
    fun k => le_add_of_nonneg_right ha.le
  simp only [Real.volume_pi_Ico_toReal (hlow _), add_sub_cancel_left, Finset.prod_const,
    Finset.card_univ, ← pow_mul, Nat.mul_comm]

private theorem integral_gridStep {a : ℝ} (ha : 0 < a) (F : (ι → κ → ℝ) → ℝ)
    (hF : Integrable fun x => F (gridSample a (gridSite a x))) :
    (∫ x, F (gridSample a (gridSite a x))) =
      ∑' z : ι → κ → ℤ, a ^ (Fintype.card ι * Fintype.card κ) * F (gridSample a z) := by
  let step := fun x => F (gridSample a (gridSite a x))
  have hmeas (z : ι → κ → ℤ) : MeasurableSet (gridCell a z) :=
    (measurableSet_singleton z).preimage (measurable_gridSite a)
  have hdisj : Pairwise (fun z w : ι → κ → ℤ => Disjoint (gridCell a z) (gridCell a w)) :=
    fun _ _ hne => pairwiseDisjoint_fiber (gridSite a) univ (mem_univ _) (mem_univ _) hne
  have hunion : ⋃ z : ι → κ → ℤ, gridCell a z = univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => mem_iUnion.2 ⟨gridSite a x, rfl⟩⟩
  calc
    (∫ x, step x) = ∫ x in ⋃ z : ι → κ → ℤ, gridCell a z, step x := by
      rw [hunion, Measure.restrict_univ]
    _ = ∑' z : ι → κ → ℤ, ∫ x in gridCell a z, step x :=
      integral_iUnion hmeas hdisj hF.integrableOn
    _ = _ := by
      apply tsum_congr
      intro z
      have hconst : EqOn step (fun _ => F (gridSample a z)) (gridCell a z) := by
        intro x hx
        change gridSite a x = z at hx
        simp only [step, hx]
      rw [setIntegral_congr_fun (hmeas z) hconst, setIntegral_const, Measure.real_def,
        measure_gridCell ha, smul_eq_mul]

/-- Cubical Riemann sums on a finite, two-index coordinate space converge to its product
Lebesgue integral. The mesh may follow any eventually positive sequence tending to zero. -/
theorem tendsto_product_lattice_riemann_sum {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hapos : ∀ᶠ j in atTop, 0 < a j)
    {F : (ι → κ → ℝ) → ℝ} (hF : Continuous F) (hcompact : HasCompactSupport F) :
    Tendsto (fun j => ∑' z : ι → κ → ℤ,
      (a j) ^ (Fintype.card ι * Fintype.card κ) * F (fun i k => a j * (z i k : ℝ)))
      atTop (𝓝 (∫ x, F x)) := by
  let step (j : ℕ) (x : ι → κ → ℝ) := F (gridSample (a j) (gridSite (a j) x))
  have hmeas (j : ℕ) : AEStronglyMeasurable (step j) volume :=
    (hF.measurable.comp ((continuous_gridSample (a j)).measurable.comp
      (measurable_gridSite (a j)))).aestronglyMeasurable
  obtain ⟨R, hR⟩ := hcompact.isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuous hF
  let S := Metric.closedBall (0 : ι → κ → ℝ) (R + 1)
  let bound := S.indicator (fun _ => B)
  have hbound_int : Integrable bound volume := by
    rw [show bound = S.indicator (fun _ => B) by rfl,
      integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have hlt : ∀ᶠ j in atTop, a j < 1 := ha (Iio_mem_nhds zero_lt_one)
  have hsmall : ∀ᶠ j in atTop, 0 < a j ∧ a j ≤ 1 :=
    hapos.and (hlt.mono fun _ hj => hj.le)
  have hbound : ∀ᶠ j in atTop, ∀ x, ‖step j x‖ ≤ bound x := by
    filter_upwards [hsmall] with j hj x
    by_cases hx : x ∈ S
    · simpa only [bound, indicator_of_mem hx] using hB (gridSample (a j) (gridSite (a j) x))
    · have hzero : step j x = 0 := by
        by_contra hn
        let y := gridSample (a j) (gridSite (a j) x)
        have hy : y ∈ tsupport F := subset_tsupport _ (Function.mem_support.mpr hn)
        have hxy : ‖x - y‖ ≤ 1 := by
          rw [norm_sub_rev]
          exact (norm_gridSample_sub_le hj.1 x).trans hj.2
        apply hx
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖x‖ = ‖x - y + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ R + 1 := by linarith [hR y hy]
      simp [bound, hx, hzero]
  have hstep (x : ι → κ → ℝ) : Tendsto (fun j => step j x) atTop (𝓝 (F x)) := by
    apply hF.continuousAt.tendsto.comp
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hapos, ha (Iio_mem_nhds hε)] with j hj hje
    exact (norm_gridSample_sub_le hj x).trans_lt hje
  have hlim : Tendsto (fun j => ∫ x, step j x) atTop (𝓝 (∫ x, F x)) :=
    tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hmeas)
      (hbound.mono fun _ hj => Eventually.of_forall hj) hbound_int (Eventually.of_forall hstep)
  apply hlim.congr'
  filter_upwards [hapos, hbound] with j hj hjb
  exact integral_gridStep hj F (hbound_int.mono' (hmeas j) (Eventually.of_forall hjb))

/-- Cubical Riemann sums along a positive mesh sequence converge to the joint integral. -/
theorem tendsto_joint_latticeRiemannSum {a : ℕ → ℝ} (ha : IsMesh a) {n : ℕ}
    {f : Config 2 n → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun j => ∑' z : Fin n → Site,
      (a j) ^ (3 * n) * f (fun i => latticePoint (a j) (z i))) atTop (𝓝 (∫ x, f x)) := by
  change Tendsto (fun j => ∑' z : Fin n → Fin (2 + 1) → ℤ,
    (a j) ^ (3 * n) * f (fun i k => a j * (z i k : ℝ))) atTop (𝓝 (∫ x, f x))
  simpa only [Fintype.card_fin, Nat.mul_comm n 3] using
    tendsto_product_lattice_riemann_sum ha.2 (Eventually.of_forall ha.1) hf hs

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
