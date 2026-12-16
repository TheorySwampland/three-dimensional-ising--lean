module

public import UniqueCFT.Lattice.Even.Sample.Substitution
public import UniqueCFT.Lattice.Even.Sample.Window
public import UniqueCFT.Lattice.Even.WickReadoutBound
import IsingI.Moments

/-!
# Mixed moment convergence for nearby lattice samplers

Sampler changes are coupled on the same critical configuration. Replacing
one factor costs its mean-square error times a bounded complementary
moment, so the sampler need not satisfy lattice translation symmetry.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Sampling

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
  {μ : FieldLaw} {K : CorrelationKernel} {R : ℝ} {n : ℕ}

private lemma readout_prod_memLp {a B : ℝ} (ν : CriticalState) (p : NormalizationTest)
    (P : Fin n → Grid a) (R : ℝ) (f : Fin n → Point 2 → ℝ)
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ B) (s : Finset (Fin n)) :
    MemLp (fun σ => ∏ i ∈ s, readout ν p (P i) R (f i) σ) 2 ν.val.toMeasure := by
  have h : Measurable (fun σ => ∏ i ∈ s, readout ν p (P i) R (f i) σ) :=
    Finset.measurable_prod _ (fun i _ => measurable_readout ν p (P i) R (hm i))
  refine MemLp.of_bound h.aestronglyMeasurable
    (∏ _i ∈ s, |(normalization ν p a)⁻¹| * ∫ _x, B ∂localVolume R) ?_
  refine Eventually.of_forall fun σ => ?_
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => abs_readout_le ν p (P i) R (hb i) σ)

/-- Each coordinate may have its own measurable grid rule. -/
theorem tendsto_readout_product (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : 0 < R)
    (P : ∀ j, Fin n → Grid (mesh j)) (f : Fin n → RealTest)
    (hc : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hs : ∀ i x, f i x ≠ 0 → ‖x‖ + 1 ≤ R) :
    Tendsto (fun j => ∫ σ, ∏ i, readout ν p (P j i) R (f i) σ ∂ν.val.toMeasure)
      atTop (𝓝 (mixedMoment μ f)) := by
  let Q := fun j => floorGrid (hμ.1.1 j)
  let u := fun i => sampledWeights hμ.1 Q (f i)
  let F := fun j i => readout ν p (Q j) R ((u i).weight j)
  let G := fun j i => readout ν p (P j i) R (f i)
  obtain ⟨B₀, hb₀⟩ := common_test_bound f
  have select (j : ℕ) (s : Finset (Fin n)) :
      ∃ (P' : Fin n → Grid (mesh j)) (f' : Fin n → Point 2 → ℝ),
        (∀ i, Measurable (f' i)) ∧ (∀ i x, |f' i x| ≤ B₀) ∧
        ∀ i, selectFactors F G j s i = readout ν p (P' i) R (f' i) := by
    refine ⟨fun i => if i ∈ s then P j i else Q j,
      fun i => if i ∈ s then (f i : Point 2 → ℝ) else (u i).weight j, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact (f i).continuous.measurable
      · exact (u i).measurable j
    · intro i x
      dsimp only
      split
      · exact hb₀ i x
      · exact hb₀ i (latticePoint (mesh j) ((Q j).site x))
    · intro i
      by_cases hi : i ∈ s <;> simp [selectFactors, F, G, hi]
  apply tendsto_prod_substitution F G
  · intro j s t
    obtain ⟨P', f', hm, hb, he⟩ := select j s
    simp_rw [he]
    exact readout_prod_memLp ν p P' R f' hm hb t
  · obtain ⟨B, _, hb⟩ := readout_prod_sq_bound (ν := ν) hμ hK hR n B₀
    refine ⟨B, ?_⟩
    filter_upwards [hb] with j hj
    intro s t
    obtain ⟨P', f', hm, hbf, he⟩ := select j s
    simp_rw [he]
    exact hj P' f' hm hbf t
  · intro i
    exact tendsto_readout_difference_sq (ν := ν) hμ hK hR (fun j => P j i) Q
      (exactWeights (f i)) (u i)
  · have h := ((IsingI.mixed_moments_converge ν p mesh μ hμ).1 n f).2.2
    refine h.congr' ?_
    filter_upwards [hμ.1.2.eventually_le_const zero_lt_one] with j hj
    rw [normalized_mixed_eq _ _ (hμ.1.1 j)]
    refine integral_congr_ae (Eventually.of_forall fun σ => Finset.prod_congr rfl fun i _ => ?_)
    exact (floor_readout ν p (hμ.1.1 j) (hc i)
      (fun x hx => (add_le_add_right hj _).trans (hs i x hx)) σ).symm

/-- A localized sample integral converges to the same mixed moment. -/
theorem tendsto_sample_product (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : 0 < R)
    (P : ∀ j, Fin n → Grid (mesh j)) (f : Fin n → RealTest)
    (hc : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hs : ∀ i x, f i x ≠ 0 → ‖x‖ + 1 ≤ R) :
    Tendsto (fun j => ∫ y, productWeight f y *
      spinMomentDensity ν p (mesh j) (fun i => (P j i).site (y i)) ∂configurationVolume R n)
      atTop (𝓝 (mixedMoment μ f)) := by
  obtain ⟨_, hb⟩ := common_test_bound f
  exact (tendsto_readout_product hμ hK hR P f hc hs).congr fun j =>
    integral_readout_prod ν p (P j) R (fun i => f i) (fun i => (f i).continuous.measurable) hb

end UniqueCFT.Sampling

end
