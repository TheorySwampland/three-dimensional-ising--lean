module

public import StressTensor.Affine.Edge.Noise
public import UniqueCFT.Observation.SignalSubgaussian

/-! Linearize each square with a single auxiliary real Gaussian. Convexity
then bounds the squared norm of the low report without requiring that
different cells be independent under the Ising law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Signal
open StressTensor.Affine.Translation

variable {Ω : Type*} [Fintype Ω] {p X : Ω → ℝ} {a c : ℝ}

/-- A finite-law subgaussian proxy gives the sharp one-dimensional
square exponential estimate at one quarter of its inverse variance. -/
theorem square_le (hx : Subgaussian p X a)
    (hc : 0 ≤ c) (hsmall : c * a ^ 2 ≤ 1 / 4) :
    (∑ ω, p ω * Real.exp (c * X ω ^ 2)) ≤ Real.sqrt 2 := by
  let I : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hi : ‖I‖ = 1 := ContinuousLinearMap.norm_id
  let r := Real.sqrt (2*c)
  have hr : r ^ 2 = 2*c := Real.sq_sqrt (by positivity)
  have hm (ω : Ω) : mgf I (stdGaussian ℝ) (r * X ω) = Real.exp (c * X ω ^ 2) := by
    rw [Gaussian.mgf_dual, hi, mul_pow, hr]
    ring_nf
  have hint (ω : Ω) : Integrable (fun y => Real.exp ((r * X ω) * I y)) (stdGaussian ℝ) := by
    rw [← mgf_pos_iff, hm]
    exact Real.exp_pos _
  have hu := Gaussian.exp_sq_dual_le I (a := c * a ^ 2) (by simpa only [hi, one_pow, mul_one])
  simp_rw [← hm, mgf, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun ω _ => (hint ω).const_mul _)]
  refine (integral_mono (integrable_finsetSum _ (fun ω _ => (hint ω).const_mul _))
    hu.1 ?_).trans hu.2
  intro y
  have he (ω : Ω) : r * X ω * I y = r * I y * X ω := mul_right_comm _ _ _
  have hs : a ^ 2 * (r * I y) ^ 2 / 2 = c * a ^ 2 * I y ^ 2 := by
    rw [mul_pow, hr]
    ring
  simpa only [he, hs] using hx.bound (r * I y)

variable {κ : Type} [Fintype κ]

theorem family_square (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (F : κ → Ω → ℝ) (hf : ∀ k, Subgaussian p (F k) a) (hc : 0 ≤ c)
    (hsmall : c * (Fintype.card κ : ℝ) * a ^ 2 ≤ 1 / 4) :
    (∑ ω, p ω * Real.exp (c * ∑ k, (F k ω)^2)) ≤ Real.sqrt 2 := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let := finiteLaw_probability hp h1
  have hK : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hm (k : κ) : SquareExpBound (finiteLaw p) (F k)
      (c * ∑ _j : κ, (1 : ℝ)) (Real.sqrt 2) := by
    refine ⟨Integrable.of_finite, ?_⟩
    rw [integral_finiteLaw hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact square_le (hf k) (by positivity) hsmall
  rw [← integral_finiteLaw hp]
  exact (weighted_square_exp (w := fun _ : κ => 1) (m := F) (c := c)
    (h := fun ω => Real.exp (c * ∑ k, (F k ω)^2)) (fun _ => zero_le_one) hK hm
    (measurable_of_finite _).aestronglyMeasurable (Eventually.of_forall fun _ =>
      (Real.exp_pos _).le) (Eventually.of_forall fun _ => by simp)).2

variable [DecidableEq κ] {D : Finset Site} (π : ↥D → κ)

theorem projected_square (ν : CriticalState) {s K : ℝ}
    (F : State D → Space D)
    (hf : ∀ k, Subgaussian (prior ν D) (fun ω => s * coeff π k (F ω)) a)
    (hK : 0 < K) (hk : 4 * (Fintype.card κ : ℝ) * a ^ 2 ≤ K) :
    (∑ ω, prior ν D ω * Real.exp (s ^ 2 * ‖block π (F ω)‖ ^ 2 / K)) ≤ Real.sqrt 2 := by
  have hc : K⁻¹ * (Fintype.card κ : ℝ) * a ^ 2 ≤ 1 / 4 := by
    rw [mul_assoc, ← div_eq_inv_mul, div_le_div_iff₀ hK (by norm_num : (0:ℝ) < 4)]
    linarith
  simpa only [block_norm, div_eq_inv_mul, mul_pow, ← Finset.mul_sum] using
    family_square (prior_nonneg ν D) (prior_total ν D) _ hf (inv_nonneg.mpr hK.le) hc

end StressTensor.Affine.Edge
end
