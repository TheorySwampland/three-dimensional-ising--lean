module

public import StressTensor.Orbit.Drift

/-! There is a common pointwise kernel for all shifts tending to zero.
Differences of the integrated kernels vanish by the uniform tail bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Separation
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest}
    {mesh : ℕ → ℝ} {μ η : FieldLaw} {K : CorrelationKernel}
    {z : ℝ → NormalizationFactor} {A : WightmanFamily 2} {Δ : ℝ}
    {R B δ : ℝ} {f : Point 2 → ℝ}
    {g h : Fin 4} {u v w y : ℕ → Shift}

theorem tendsto_cross_loc (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (g h : Fin 4) (x : Config 2 2) (i : Fin (2 * 2)) :
    Tendsto (fun n => (crossPlan g h (u n) (v n)).loc x i) atTop
      (𝓝 ((crossPlan g h 0 0).loc x i)) := by
  let j : PairLabel 2 := finProdFinEquiv.symm i
  refine tendsto_const_nhds.add ?_
  change Tendsto (fun n => ![u n,v n] j.1 j.2) atTop (𝓝 (![(0 : Shift),0] j.1 j.2))
  rcases (show j.1 = 0 ∨ j.1 = 1 by omega) with e|e
  · rw [e]
    exact tendsto_pi_nhds.mp hu j.2
  rw [e]
  exact tendsto_pi_nhds.mp hv j.2

theorem tendsto_grid (hm : IsVanishingMesh mesh) (P : ∀ n, Grid (mesh n))
    {x : ℕ → Point 2} {b : Point 2} (hx : Tendsto x atTop (𝓝 b)) :
    Tendsto (fun n => latticePoint (mesh n) ((P n).site (x n))) atTop (𝓝 b) := by
  have he : Tendsto (fun n => latticePoint (mesh n) ((P n).site (x n)) - x n)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (P n).close _) hm.2)
  simpa only [sub_add_cancel,zero_add] using he.add hx

theorem cross_tail
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (hR : 0 < R)
    (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : ∀ x, f x ≠ 0 → δ ≤ ‖act g x - act h x‖)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) :
    Tail (configurationVolume R 2) (fun n => crossDensity ν p (P n) g h (u n) (v n) f) := by
  refine Plan.moment_tail (fun n => crossPlan g h (u n) (v n))
    (fun n => crossGrid (P n) g h) hμ hK (half_pos hδ)
    (show 0 < 2 * (R+1) by positivity) (crossWeight_bound hb) ?_
  filter_upwards [eventually_small hδ hu,eventually_small hδ hv] with n hn hm
  exact cross_good R hδ hg hn hm

theorem cross_limit
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (R : ℝ) (hδ : 0 < δ)
    (hg : ∀ x, f x ≠ 0 → δ ≤ ‖act g x - act h x‖)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) :
    ∀ᵐ x ∂configurationVolume R 2,
      Tendsto (fun n => crossDensity ν p (P n) g h (u n) (v n) f x) atTop
        (𝓝 (crossWeight f x * K (2*2) ((crossPlan g h 0 0).loc x))) := by
  have h0 : ‖(0 : Shift)‖ ≤ min 1 (δ/4) := by rw [norm_zero]; positivity
  filter_upwards [cross_good R hδ hg h0 h0] with x hx
  by_cases he : crossWeight f x = 0
  · simp only [crossDensity,he,zero_mul]
    exact tendsto_const_nhds
  have hi : Function.Injective ((crossPlan g h 0 0).loc x) := by
    intro i j hij
    exact by_contra fun ne => (hx he i j ne).1 hij
  refine tendsto_const_nhds.mul (probe_limit hc hμ hK hi
    (u := fun n => (crossPlan g h (u n) (v n)).sampleSites (crossGrid (P n) g h) x) ?_)
  exact fun i => tendsto_grid hμ.1 (fun n => crossGrid (P n) g h i)
    (tendsto_cross_loc hu hv g h x i)

theorem cross_difference
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : ∀ x, f x ≠ 0 → δ ≤ ‖act g x - act h x‖)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => ∫ σ,
      placed ν p (P n) g h R f (u n) σ * placed ν p (P n) g h R f (v n) σ -
      placed ν p (P n) g h R f (w n) σ * placed ν p (P n) g h R f (y n) σ
      ∂ν.val.toMeasure) atTop (𝓝 0) := by
  have ht := (cross_tail hμ hK P hR hb hδ hg hu hv).sub
    (cross_tail hμ hK P hR hb hδ hg hw hy)
  have hi (n : ℕ) (a b : Shift) := integrable_placed_mul ν p (P n) g h R a b hf hb
  have hj (n : ℕ) (a b : Shift) := integrable_crossDensity ν p (P n) g h R a b hf hb
  apply Tendsto.congr' _ (ht.tendsto_zero
    (fun n => ((hj n (u n) (v n)).sub (hj n (w n) (y n))).aestronglyMeasurable) ?_)
  · refine Eventually.of_forall fun n => ?_
    dsimp only
    rw [integral_sub (hi n _ _) (hi n _ _),integral_placed_mul _ _ _ _ _ _ _ _ hf hb,
      integral_placed_mul _ _ _ _ _ _ _ _ hf hb,integral_sub (hj n _ _) (hj n _ _)]
  filter_upwards [cross_limit hc hμ hK P R hδ hg hu hv,cross_limit hc hμ hK P R hδ hg hw hy]
    with x hx hy
  simpa only [sub_self] using hx.sub hy

end StressTensor.Orbit
end
