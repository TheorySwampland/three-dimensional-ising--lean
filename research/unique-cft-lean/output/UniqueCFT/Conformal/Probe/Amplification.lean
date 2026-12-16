module

public import UniqueCFT.Conformal.Probe.Displacement
public import UniqueCFT.Observation.MixtureContraction
public import UniqueCFT.Observation.MixtureConditionalInverse
import Mathlib.Tactic.Positivity

/-! A single local overlap window controls the two signs of a conditional
density moment. The proof applies the pullback to every tensor order before
summing. The weight and the spatial map do not depend on the exterior
record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory ProbabilityTheory Observation Observation.Mixture Observation.Collision Overlap

variable {B Ω X E : Type*} [MeasurableSpace B] [MeasurableSpace X]
    [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {μ ν : Measure X}
    [IsFiniteMeasure μ] [SigmaFinite ν] {p : B → Ω → ℝ} {ξ : Ω → X → ℝ}
    {g : X → ℝ → X} {t W J C c K a : ℝ} {s : Regime} {u : X → ℝ} {S : Ω → E}

/-- A common bound on the magnetic weight contributes one factor for
each independent position of the tensor. -/
theorem Pairing.profile_contraction (h : Pairing μ S S (profile ξ g u t) (profile ξ g u t))
    (hu : ∀ᵐ x ∂μ, |u x| ≤ W) {n : ℕ}
    (hl : MemLp (fun z => weightedMoment (p z.1) 1 (profile ξ g u t) z.2) 2
      (ρ.prod (locations μ n)))
    (hk : MemLp (fun z => kernel p ξ n z.1 (positions g z.2 t)) 2 (ρ.prod (locations μ n))) :
    (∫ b, contraction (p b) (p b) S S n ∂ρ) ≤
      (W ^ 2) ^ n * ∫ z, kernel p ξ n z.1 (positions g z.2 t) ^ 2 ∂ρ.prod (locations μ n) := by
  have he : (∫ b, contraction (p b) (p b) S S n ∂ρ) =
      ∫ z, weightedMoment (p z.1) 1 (profile ξ g u t) z.2 ^ 2 ∂ρ.prod (locations μ n) := by
    rw [integral_prod _ hl.integrable_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    simpa only [sq] using (h.integral_mul (p b) (p b) n).2.symm
  have hv : ∀ᵐ z ∂ρ.prod (locations μ n), ∀ j, |u (z.2 j)| ≤ W := by
    apply Measure.quasiMeasurePreserving_snd.ae
      (p := fun x : Fin n → X => ∀ j, |u (x j)| ≤ W)
    exact ae_all_iff.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := j)).eventually hu
  rw [he, ← integral_const_mul]
  refine integral_mono_ae hl.integrable_sq (hk.integrable_sq.const_mul _) ?_
  filter_upwards [hv] with z hz
  rw [weighted_profile, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← Finset.prod_pow]
  exact (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ =>
    sq_le_sq.mpr ((hz j).trans (le_abs_self W)))).trans_eq (by simp)

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (mp : ∀ i, Measurable fun b => p b i)
    (hp : ∀ b i, 0 ≤ p b i) (hp1 : ∀ b, ∑ i, p b i = 1)
    (mξ : ∀ i, Measurable (ξ i))
    (hJ : 0 ≤ J) (hc : 0 < c) (hK : 1 ≤ K) (hC : labelConstant K c ≤ C)
    (hw : Window ρ p ξ s.γ c K ν s.l)
    (hg : ∀ n : ℕ, Pullback (locations μ n) (locations ν n)
      (fun x => positions g x t) (J ^ n))
    (hu : ∀ᵐ x ∂μ, |u x| ≤ W) (hm : ∀ i, Measurable (profile ξ g u t i))
    (hs : Pairing μ S S (profile ξ g u t) (profile ξ g u t))

include mp hp hp1 mξ hJ hc hK hC hw hg hu hm hs

/-- A small window yields the amplified second moment with no extra
integrability condition on the conditional spin law. -/
theorem Pairing.amplified_of_window
    (hr : a ^ 2 * (W ^ 2 * kernelRatio s J C) < 1) :
    RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity p (fun i => a • S i))
      2 (1 - a ^ 2 * (W ^ 2 * kernelRatio s J C))⁻¹ := by
  refine conditional_second_of_contraction ρ p S mp hp hp1
    (mul_nonneg (sq_nonneg _) (mul_nonneg hJ (sq_nonneg _))) hr ?_
  intro n
  obtain ⟨hi, hb⟩ := endpoint_bound mp hp hp1 mξ hc hK hw (hg n)
  refine (hs.profile_contraction hu (hs.memLp mp hp hp1 hm n) hi).trans ?_
  rw [mul_pow (W ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left (hb.trans ?_) (pow_nonneg (sq_nonneg _) n)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (mul_nonneg hJ (sq_nonneg _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg labelConstant_nonneg (Real.rpow_nonneg s.pos.le _))
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg s.pos.le _)) 2) hJ

/-- Both signs of any prescribed real power are controlled on the same
window by reducing its size before the microscopic limit. -/
theorem Pairing.moments_of_window (ha : 1 ≤ a)
    (hr : amplification a ^ 2 * (W ^ 2 * kernelRatio s J C) < 1) :
    let K' := (1 - amplification a ^ 2 * (W ^ 2 * kernelRatio s J C))⁻¹
    RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity p S) a K' ∧
    RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity p S) (-a) K' :=
  conditional_rpowBound_of_amplified ρ p S mp hp hp1 ha
    (hs.amplified_of_window mp hp hp1 mξ hJ hc hK hC hw hg hu hm hr)

end UniqueCFT.Probe
end
