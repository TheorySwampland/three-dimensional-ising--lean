module

public import StressTensor.Agreement.Main
import StressTensor.Agreement.Limit

/-! On separated test supports a moving-site limit gives the integrated
measurement even before there is a limiting calibration. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {L : ℝ → ℝ × ℝ} {K : MixedKernel} {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}

/-- Only the single-stress part of the moving-site assertion is used.
Here the argument of L is 1/a, the radius in lattice units. -/
def MovingSingle (ν : CriticalState) (z : ℝ → NormalizationFactor) (L : ℝ → ℝ × ℝ)
    (K : MixedKernel) : Prop :=
  ∀ (m : ℕ) (p : Position m), IsSeparated ![p.1] p.2 →
    ∀ (A : Tensor) (v : ℝ → Node m), Tendsto (fun a => locate a (v a)) (𝓝[>] 0) (𝓝 p) →
      Tendsto (fun a => latticeMoment ν z (L a⁻¹) a ![(v a).1] (v a).2 ![A])
        (𝓝[>] 0) (𝓝 (K 1 m ![p.1] p.2 ![A]))

/-- The matrix test and magnetic factors follow the actual moving
locations. No convergence of either component of L is needed. -/
theorem moving_table (hm : MovingSingle ν z L K) (hH : IsTensorTest H) (f : Fin m → RealTest)
    (p : Position m) (hp : IsSeparated ![p.1] p.2) (v : ℝ → Node m)
    (hv : Tendsto (fun a => locate a (v a)) (𝓝[>] 0) (𝓝 p)) :
    Tendsto (fun a => table ν z (L a⁻¹) H f a (v a)) (𝓝[>] 0) (𝓝 (integrand K H f p)) := by
  have ht (A : Tensor) := hm m p hp A v hv
  have he : K 1 m ![p.1] p.2 ![H p.1] =
      ∑ i, ∑ j, H p.1 i j * K 1 m ![p.1] p.2 ![Matrix.single i j 1] := by
    refine tendsto_nhds_unique ((ht (H p.1)).congr fun a =>
      lattice_components ν z (L a⁻¹) a (v a).1 (v a).2 (H p.1)) ?_
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (ht (Matrix.single i j 1)).const_mul (H p.1 i j)
  unfold table integrand
  rw [he]
  apply Tendsto.mul
  · simp_rw [lattice_components ν z _ _ _ _ (H (latticePoint _ _))]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (((hH.2.2 i j).continuous.tendsto p.1).comp hv.fst_nhds).mul
        (ht (Matrix.single i j 1))
  exact tendsto_finsetProd _ fun i _ =>
    ((f i).continuous.tendsto _).comp (tendsto_pi_nhds.mp hv.snd_nhds i)

private theorem table_control (hm : MovingSingle ν z L K) (hH : IsTensorTest H)
    (hf : IsCompactFamily f) (hs : ∀ p ∈ window H f, IsSeparated ![p.1] p.2) :
    ∃ S : Set (Position m), IsCompact S ∧ ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p,
      |step ν z (L a⁻¹) H f a p| ≤ S.indicator (fun _ => B) p := by
  classical
  have hw := compact_window hH hf
  obtain ⟨R, hR⟩ := hw.isBounded.exists_norm_le
  let S := Metric.closedBall (0 : Position m) (R+1)
  obtain ⟨B, hB⟩ := compact_bound hw (fun a r => table ν z (L a⁻¹) H f a r)
    (fun p hp v hv => ⟨_, moving_table hm hH f p (hs p hp) v hv⟩)
  refine ⟨S, isCompact_closedBall _ _, |B|, ?_⟩
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const zero_lt_one, hB] with a ha ha' hb p
  by_cases h : locate a (select a p) ∈ window H f
  · have hp : p ∈ S := by
      unfold S
      rw [Metric.mem_closedBall, dist_zero_right]
      have he := norm_le_norm_sub_add p (locate a (select a p))
      rw [norm_sub_rev] at he
      change a ≤ 1 at ha'
      exact he.trans ((add_le_add (locate_bound ha p) (hR _ h)).trans (by linarith only [ha']))
    rw [Set.indicator_of_mem hp]
    exact (hb _ h).trans (le_abs_self _)
  rw [step, table_off_window ν z _ h, abs_zero]
  exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) p

/-- A limit of the integrated measurement for every separated test
family in the varying shear scales. -/
theorem single_limit (hm : MovingSingle ν z L K) (hH : IsTensorTest H)
    (hf : IsCompactFamily f) (hs : ∀ p ∈ window H f, IsSeparated ![p.1] p.2) :
    Integrable (integrand K H f) volume ∧
      Tendsto (fun a => smearedMoment ν z (L a⁻¹) a H f) (𝓝[>] 0) (𝓝 (∫ p, integrand K H f p)) := by
  obtain ⟨S, hS, B, hB⟩ := table_control hm hH hf hs
  let u := fun a : ℝ => step ν z (L a⁻¹) H f a
  have ht : ∀ᵐ p ∂volume, Tendsto (fun a => u a p) (𝓝[>] 0) (𝓝 (integrand K H f p)) :=
    (ae_separated m).mono fun p hp => moving_table hm hH f p hp (fun a => select a p)
      (locate_tendsto p)
  have hdom : Integrable (S.indicator fun _ => B) volume :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  have hi (a : ℝ) (ha : 0 < a) : AEStronglyMeasurable (u a) volume :=
    (integral_step ν z (L a⁻¹) ha hH hf).1.aestronglyMeasurable
  have hbn : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p, ‖u a p‖ ≤ S.indicator (fun _ => B) p := by
    simpa only [Real.norm_eq_abs, u] using hB
  obtain ⟨a, _, ha, ha0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hv : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha0, Eventually.of_forall ha⟩
  have hg := aestronglyMeasurable_of_tendsto_ae atTop (fun n => hi _ (ha n))
    (ht.mono fun _ hx => hx.comp hv)
  refine ⟨hdom.mono' hg (ht.mono fun p hp => le_of_tendsto hp.norm (hbn.mono fun a h => h p)), ?_⟩
  have hlim := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.mono self_mem_nhdsWithin fun a ha => hi a ha)
    (hbn.mono fun _ h => Eventually.of_forall h) hdom ht
  exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun a ha =>
    (integral_step ν z (L a⁻¹) ha hH hf).2)

/-- The input is definitionally the moving-scale limit. Stating it here
avoids a dependency on any particular construction of that scale. -/
theorem variable_limit
    (hm : ∀ (k m : ℕ) (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
      ∀ (A : Fin k → Tensor) (p : ℝ → Fin k → Site) (q : ℝ → Fin m → Site),
        (∀ i, Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (x i))) →
        (∀ j, Tendsto (fun a => latticePoint a (q a j)) (𝓝[>] 0) (𝓝 (y j))) →
        Tendsto (fun a => latticeMoment ν z (L a⁻¹) a (p a) (q a) A)
          (𝓝[>] 0) (𝓝 (K k m x y A)))
    (hH : IsTensorTest H) (hf : IsCompactFamily f)
    (hs : ∀ x ∈ tsupport H, ∀ y : Config 2 m,
      (∀ i, y i ∈ tsupport (f i : Point 2 → ℝ)) → IsSeparated ![x] y) :
    Integrable (integrand K H f) volume ∧
      Tendsto (fun a => smearedMoment ν z (L a⁻¹) a H f) (𝓝[>] 0) (𝓝 (∫ p, integrand K H f p)) := by
  apply single_limit _ hH hf (fun p hp => hs p.1 hp.1 p.2 hp.2)
  intro m p hp A v hv
  refine hm 1 m ![p.1] p.2 hp ![A] (fun a => ![(v a).1]) (fun a => (v a).2)
    ?_ (tendsto_pi_nhds.mp hv.snd_nhds)
  intro i
  rw [Subsingleton.elim i 0]
  exact hv.fst_nhds

end StressTensor.Agreement
end
