module

public import StressTensor.Orbit.Power
public import StressTensor.Orbit.Dyadic
public import StressTensor.Orbit.Single
public import StressTensor.Route.Polynomial.Regular.Fatou
import UniqueCFT.Lattice.Even.WickLimit

/-! The dyadic moment estimates pass from the exact spin state to the
smoothed pair on the limiting probability space by Fatou's lemma. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a R B δ : ℝ}
    {mesh : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel}
    {f : Point 2 → ℝ} {g h : Fin 4}

theorem regular_dyadic (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (r : Seed) (t : ℝ) (ht : 0 < t) (g h : Fin 4) (R : ℝ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (k : ℕ) {M : ℝ}
    (he : ∀ᵐ e ∂configurationVolume 1 2,
      (∫ σ, (placed ν p P g h R f (t • e) σ ^ (2^k : ℕ))^2 ∂ν.val.toMeasure) ≤ M) :
    (∫ σ, (regular ν p P r t ht g h R f σ ^ (2^k : ℕ))^2 ∂ν.val.toMeasure) ≤ M := by
  let F (e : Shift) (σ : SpinConfiguration) := placed ν p P g h R f (t • e) σ
  have hv : Measurable (fun z : Shift × SpinConfiguration => t • z.1) :=
    (show Continuous (fun x : Shift => t • x) from continuous_const_smul t).measurable.comp
      measurable_fst
  have hm : Measurable (Function.uncurry F) :=
    (measurable_placed_shift ν p P g h R f hf).comp (hv.prodMk measurable_snd)
  simp_rw [regular_eq_integral_placed _ _ _ _ _ _ _ _ _ _ hf hb]
  exact seed_averaged_dyadic r k hm
    (fun e => abs_placed_le ν p P g h R f hb (t • e)) he

theorem regular_power_bound
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (r : Seed) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : PairGap g h f δ) (k : ℕ) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ min 1 (δ/4) →
      (∫ σ, (regular ν p (P n) r t ht g h R f σ ^ (2^k : ℕ))^2 ∂ν.val.toMeasure) ≤ M := by
  obtain ⟨M,hM⟩ := placed_power_bound hμ hK P hR hf hb hδ hg (2^k*2)
  refine ⟨M,?_⟩
  filter_upwards [hM] with n hn
  intro t ht hsmall
  refine regular_dyadic _ _ _ _ _ _ _ _ _ hf hb k ?_
  filter_upwards [ae_configuration 1 2] with e he
  have h : ‖t • e‖ ≤ min 1 (δ/4) := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr he.2)).trans hsmall
  simpa only [pow_mul] using hn _ h

theorem smooth_power_bound
    (w : Transfer.Realization ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (r : Seed) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : PairGap g h f δ) (k : ℕ) :
    ∃ M : ℝ, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ min 1 (δ/4) →
      Integrable (fun ω => (smooth r t ht g h R f ω ^ (2^k : ℕ))^2) μ.toMeasure ∧
      (∫ ω, (smooth r t ht g h R f ω ^ (2^k : ℕ))^2 ∂μ.toMeasure) ≤ M := by
  obtain ⟨M,hM⟩ := regular_power_bound w.limit hK P r hR hf hb hδ hg k
  refine ⟨M,fun t ht hsmall => ?_⟩
  let X n := regular ν p (P n) r t ht g h R f
  let Y := smooth r t ht g h R f
  have hx (n) : Measurable (X n) := measurable_regular ν p (P n) r t ht g h R hf
  have hy : Measurable Y := measurable_smooth r t ht g h R hf
  have hm n := (hx n).comp (w.measure n).measurable
  have hl := Route.tendstoInMeasure_pow hm (regular_limit w hK P r t ht g h R f hR hf hb) (2^k)
  have hi (n) : Integrable (fun σ => (X n σ ^ (2^k : ℕ))^2) ν.val.toMeasure := by
    simpa only [pow_mul] using bounded_power (ρ := ν.val.toMeasure) (hx n)
      (abs_regular_le ν p (P n) r t ht g h R hf hb) (2^k*2)
  have hc : ∀ᶠ n in atTop, (∫ ω, ((X n ∘ w.spin n) ω ^ (2^k : ℕ))^2 ∂Coupling.law μ) ≤ M := by
    filter_upwards [hM] with n hn
    exact (pull_integral (w.measure n) (((hx n).pow_const (2^k : ℕ)).pow_const 2)).trans_le
      (hn t ht hsmall)
  obtain ⟨hp,hq⟩ := Route.memLp_square_bound
    (fun n => (hm n).pow_const (2^k : ℕ))
    ((hy.comp measurable_fst).pow_const (2^k : ℕ)) hl
    (fun n => (w.measure n).integrable_comp_of_integrable (hi n)) hc
  have hj := (hy.pow_const (2^k : ℕ)).pow_const 2
  exact ⟨((Coupling.limit_law μ).integrable_comp hj.aestronglyMeasurable).mp hp.integrable_sq,
    (pull_integral (Coupling.limit_law μ) hj).symm.trans_le hq⟩

end StressTensor.Orbit
end
