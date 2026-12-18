module

public import StressTensor.Local.Harmonic
public import UniqueCFT.Observation.Entropy.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Approximation of a signed report by the full density times a
bounded trigonometric polynomial. The bound is independent of the
dimension of the report and of the smallest spin mass. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory UniqueCFT.Observation
open scoped Topology

section Moment

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ} {A B : ℝ}

theorem l2_dominate (hu : L2Bound μ u A) (hv : AEStronglyMeasurable v μ)
    (hB : 0 ≤ B) (hle : ∀ x, |v x| ≤ B * |u x|) :
    L2Bound μ v (B*A) := by
  have ht := (hu.memLp.const_mul B).mono hv (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB] using hle x)
  refine L2Bound.of_integral_le ht (mul_nonneg hB hu.nonneg) ?_
  rw [mul_pow]
  have hi := hu.memLp.integrable_sq.const_mul (B^2)
  refine (integral_mono ht.integrable_sq hi fun x => ?_).trans ?_
  · rw [← mul_pow]
    exact sq_le_sq.mpr (by simpa only [abs_mul,abs_of_nonneg hB] using hle x)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu.integral_le (sq_nonneg _)

theorem l2_mul_bounded (hu : L2Bound μ u A) (hv : AEStronglyMeasurable v μ)
    (hB : 0 ≤ B) (hle : ∀ x, |v x| ≤ B) :
    L2Bound μ (fun x => u x * v x) (B*A) := by
  apply l2_dominate hu (hu.memLp.aestronglyMeasurable.mul hv) hB
  intro x
  rw [Pi.mul_apply, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hle _) (abs_nonneg _)

end Moment

namespace Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {p q f : E → ℝ} {B ε : ℝ}

/-- Clipping the approximants globally costs only one in the supremum
norm. The weight can be any square-integrable density. -/
theorem fit (hp : MemLp p 2 μ) (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ B) (hε : 0 < ε) :
    ∃ g : E → ℝ, Harmonic g ∧ (∀ x, |g x| ≤ B+1) ∧
      L2Bound μ (fun x => p x * (f x - g x)) ε := by
  let δ (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hδ (n) : 0 < δ n := by unfold δ; positivity
  have hδ' (n) : δ n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have ht : Tendsto δ atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose g hg hbound hnear using fun n : ℕ =>
    approximate (isCompact_closedBall (0 : E) (n : ℝ)) hf hb (hδ n)
  have hu (n x) : |g n x| ≤ B+1 :=
    (hbound n x).trans (add_le_add le_rfl (hδ' _))
  have hlim (x : E) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    rw [Metric.tendsto_nhds]
    intro a ha
    filter_upwards [ht.eventually (gt_mem_nhds ha),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖x‖)] with n he hn
    rw [Real.dist_eq]
    exact (hnear n x (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hn))).trans he
  let X (n : ℕ) (x : E) := p x * (f x - g n x)
  have hX (n) : L2Bound μ (X n) ((B+(B+1)) * ‖hp.toLp p‖) := by
    have hB := (abs_nonneg _).trans (hb 0)
    exact l2_mul_bounded ⟨hp, le_rfl⟩ (hf.sub (hg n).continuous).aestronglyMeasurable
      (by positivity) fun x => (abs_sub _ _).trans (add_le_add (hb x) (hu n x))
  have he : Tendsto (fun n => ∫ x, X n x ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence
      (fun x => (B + (B+1)) ^ 2 * p x ^ 2)
      (fun n => (hX n).memLp.integrable_sq.aestronglyMeasurable)
      (hp.integrable_sq.const_mul _) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
      apply sq_le_sq.mpr
      unfold X; rw [abs_mul, mul_comm, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (((abs_sub _ _).trans (add_le_add (hb x) (hu n x))).trans (le_abs_self _)) (abs_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      simpa only [X, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0)] using
        (((tendsto_const_nhds (x := f x)).sub (hlim x)).const_mul (p x)).pow 2
  obtain ⟨n, hn⟩ := (he.eventually_le_const (sq_pos_of_pos hε)).exists
  exact ⟨g n, hg n, hu n, L2Bound.of_integral_le (hX n).memLp hε.le hn⟩

private theorem fit_scalar (p q B : ℝ) (hp : 0 < p) (hB : 0 < B) :
    |B*q/(B*p+|q|)| ≤ B ∧ |q-p*(B*q/(B*p+|q|))| ≤ B⁻¹ * |q^2 / p| := by
  have hd : 0 < B*p+|q| := by positivity
  constructor
  · rw [abs_div, abs_mul, abs_of_pos hB, abs_of_pos hd, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hB.le
  rw [show q-p*(B*q/(B*p+|q|)) = q*|q|/(B*p+|q|) by field_simp; ring,
    abs_div,abs_mul, abs_abs, abs_of_pos hd, ← sq, sq_abs,
    abs_of_nonneg (by positivity : 0 ≤ q^2 / p),
    inv_mul_eq_div, div_div, mul_comm p B]
  exact
    div_le_div_of_nonneg_left (sq_nonneg q) (mul_pos hB hp)
      (le_add_of_nonneg_right (abs_nonneg q))

/-- A signed numerator can be approximated even at small densities.
The required inverse moment enters only through the scalar B. -/
theorem fit_ratio (hp : MemLp p 2 μ) (hpc : Continuous p) (hpos : ∀ x, 0 < p x)
    (hqc : Continuous q) {A : ℝ}
    (ha : L2Bound μ (fun x => q x ^ 2 / p x) A) (hB : 0 < B) (hε : 0 < ε) :
    ∃ g : E → ℝ, Harmonic g ∧ (∀ x, |g x| ≤ B+1) ∧
      L2Bound μ (fun x => q x - p x * g x) (B⁻¹ * A + ε) := by
  let f (x : E) := B*q x/(B*p x+|q x|)
  have hf : Continuous f := (continuous_const.mul hqc).div
    ((continuous_const.mul hpc).add hqc.abs) (fun x => by have := hpos x; positivity)
  have he (x) := fit_scalar (p x) (q x) B (hpos x) hB
  obtain ⟨g,hg,hb,hu⟩ := fit hp hf (fun x => (he x).1) hε
  have hv : L2Bound μ (fun x => q x - p x * f x) (B⁻¹ * A) :=
    l2_dominate ha (hqc.sub (hpc.mul hf)).aestronglyMeasurable
      (inv_nonneg.mpr hB.le) (fun x => (he x).2)
  exact ⟨g,hg,hb,(hv.add hu).congr (Eventually.of_forall fun x => by ring)⟩

end Harmonic
end StressTensor.Local
end
