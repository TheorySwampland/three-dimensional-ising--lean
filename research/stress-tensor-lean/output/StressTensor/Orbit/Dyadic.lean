module

public import StressTensor.Orbit.Jensen

/-! Iterating the elementary square estimate controls every dyadic
moment by an average of displaced dyadic moments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory UniqueCFT.Sampling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Shift → Ω → ℝ} {B ε : ℝ} {u : Shift → ℝ}

theorem seed_dyadic (r : Seed) (k : ℕ) (hu : Measurable u) (hb : ∀ e, |u e| ≤ B) :
    (∫ e, seedWeight r e * u e ∂configurationVolume 1 2) ^ (2^k : ℕ) ≤
      ∫ e, seedWeight r e * u e ^ (2^k : ℕ) ∂configurationVolume 1 2 := by
  induction k generalizing u B with
  | zero => simp
  | succ k ih =>
    simp_rw [pow_succ' (2 : ℕ) k, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (seed_sq r hu hb) _).trans
      (ih (hu.pow_const 2) (fun e => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb e) 2))

theorem seed_abs_le (r : Seed) (hb : ∀ e, |u e| ≤ B) :
    |∫ e, seedWeight r e * u e ∂configurationVolume 1 2| ≤ B := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((seedWeight_integrable r).mul_const B)
    (Eventually.of_forall fun e => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (seedWeight_nonneg r e)]
    exact mul_le_mul_of_nonneg_left (hb _) (seedWeight_nonneg _ _)
  rw [integral_mul_const,seedWeight_mass,one_mul]

theorem seed_averaged_integrable_sq (r : Seed) (hm : Measurable (Function.uncurry F))
    (hb : ∀ e ω, |F e ω| ≤ B) :
    Integrable (fun ω => (∫ e, seedWeight r e * F e ω ∂configurationVolume 1 2)^2) P := by
  have hj : Measurable (fun ω => (∫ e, seedWeight r e * F e ω ∂configurationVolume 1 2)^2) :=
    ((((seedWeight_measurable r).comp measurable_fst).mul hm).stronglyMeasurable.integral_prod_left'
      (μ := configurationVolume 1 2)).measurable.pow_const 2
  refine Integrable.of_bound hj.aestronglyMeasurable (B^2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (seed_abs_le r (fun e => hb e ω)) _

theorem seed_averaged_dyadic (r : Seed) (k : ℕ) (hm : Measurable (Function.uncurry F))
    (hb : ∀ e ω, |F e ω| ≤ B)
    (he : ∀ᵐ e ∂configurationVolume 1 2, (∫ ω, (F e ω ^ (2^k : ℕ))^2 ∂P) ≤ ε) :
    (∫ ω, ((∫ e, seedWeight r e * F e ω ∂configurationVolume 1 2) ^ (2^k : ℕ))^2 ∂P) ≤ ε := by
  let G (e : Shift) (ω : Ω) := F e ω ^ (2^k : ℕ)
  have hg : Measurable (Function.uncurry G) := hm.pow_const _
  have hi (e ω) : |G e ω| ≤ B ^ (2^k : ℕ) := by
    unfold G
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _ _) _
  refine le_trans ?_ (seed_averaged_sq r hg hi he)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (seed_averaged_integrable_sq r hg hi)
  refine Eventually.of_forall fun ω => ?_
  have hu : Measurable (fun e => F e ω) := hm.comp (measurable_id.prodMk measurable_const)
  cases k with
  | zero => simp [G]
  | succ k =>
    refine pow_le_pow_left₀ ?_ (seed_dyadic r (k+1) hu (fun e => hb e ω)) 2
    rw [pow_succ,pow_mul]
    exact sq_nonneg _

end StressTensor.Orbit
end
