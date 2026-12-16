module

public import IsingI.PositiveCurrent.Basic

/-! Spin averages at zero external field on an induced domain. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical FiniteSpin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (f : V → ℝ) (D : Finset V)

omit [DecidableEq E] in
/-- Spin reversal leaves every edge term unchanged and reverses a single insertion. -/
theorem zeroFirst (i : V) :
    spinAvg (fun σ => g.fieldWeight D f 1 0 σ * DSS.sgn (σ i)) = 0 := by
  let flip : (V → Bool) ≃ (V → Bool) :=
    Function.Involutive.toPerm (fun σ v => !(σ v)) (by intro σ; funext v; simp)
  have hs (b : Bool) : DSS.sgn (!b) = -DSS.sgn b := by
    cases b <;> simp [DSS.sgn]
  have hw (σ : V → Bool) : g.fieldWeight D f 1 0 (flip σ) = g.fieldWeight D f 1 0 σ := by
    change g.fieldWeight D f 1 0 (fun v => !(σ v)) = _
    simp only [fieldWeight, zero_mul, add_zero, hs, mul_neg, neg_mul, neg_neg]
  unfold spinAvg
  apply eq_zero_of_neg_eq
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Fintype.sum_equiv flip _ _ fun σ => ?_
  rw [hw]
  change _ = _ * DSS.sgn (!(σ i))
  rw [hs, mul_neg]

/-- The ambient spin average exactly cancels the factor of two per spin
in the single-current expansion, including the spins outside the domain. -/
theorem zeroMonomial (p : V → ℕ) :
    spinAvg (fun σ => g.fieldWeight D f 1 0 σ * monomial p σ) =
      g.Z D (fun v => (p v : ZMod 2)) := by
  have hw : g.fieldWeight D f 1 0 =
      boltzmann (g.edges D) (edgeExponents g.left g.right) g.coupling := by
    funext σ
    simp only [fieldWeight, boltzmann, edgeExponents, monomial_add, monomial_single,
      one_mul, zero_mul, add_zero, mul_assoc, DSS.sgn, sign]
  rw [hw, spinAvg, ← numerator, g.numerator_eq_Z, mul_div_cancel_left₀ _ (by positivity)]

theorem zeroPartition :
    spinAvg (g.fieldWeight D f 1 0) = g.Z D 0 := by
  simpa only [monomial_zero, mul_one, Pi.zero_apply, Nat.cast_zero, ← Pi.zero_def]
    using g.zeroMonomial f D 0

private theorem zeroExpectation (p : V → ℕ) :
    spinAvg (fun σ => g.fieldWeight D f 1 0 σ * monomial p σ) =
      spinAvg (g.fieldWeight D f 1 0) *
        expectation (g.edges D) (edgeExponents g.left g.right) g.coupling p := by
  rw [zeroMonomial, zeroPartition, ← Z_div_eq_expectation,
    mul_div_cancel₀ _ (g.Z_pos D).ne']

theorem zeroPair (i j : V) (_hi : i ∈ D) (_hj : j ∈ D) :
    spinAvg (fun σ => g.fieldWeight D f 1 0 σ * (DSS.sgn (σ i) * DSS.sgn (σ j))) =
      spinAvg (g.fieldWeight D f 1 0) * g.corr D i j := by
  rw [corr_eq_expectation, ← zeroExpectation]
  simp only [monomial_add, monomial_single, DSS.sgn, sign]

private theorem zeroQuartet (a b c d : V) :
    spinAvg (fun σ => g.fieldWeight D f 1 0 σ *
      (DSS.sgn (σ a) * DSS.sgn (σ b) * DSS.sgn (σ c) * DSS.sgn (σ d))) =
      spinAvg (g.fieldWeight D f 1 0) * (g.Z D (pair a b + pair c d) / g.Z D 0) := by
  rw [Z_pair_pair_div_eq_expectation, ← zeroExpectation]
  simp only [monomial_add, monomial_single, mul_assoc, DSS.sgn, sign]

omit [Fintype E] [DecidableEq E] in
private theorem avg_sum_insertion {ι : Type} (S : Finset ι) (W : (V → Bool) → ℝ)
    (A : ι → (V → Bool) → ℝ) :
    spinAvg (fun σ => W σ * ∑ i ∈ S, A i σ) =
      ∑ i ∈ S, spinAvg (fun σ => W σ * A i σ) := by
  simp only [spinAvg, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [Fintype E] [DecidableEq E] in
private theorem avg_scale_insertion (W A : (V → Bool) → ℝ) (t : ℝ) :
    spinAvg (fun σ => W σ * (t * A σ)) = t * spinAvg (fun σ => W σ * A σ) := by
  simp only [spinAvg, ← mul_div_assoc, Finset.mul_sum]
  exact congrArg (· / (2 : ℝ)^Fintype.card V) (Fintype.sum_congr _ _ fun σ => mul_left_comm _ _ _)

omit [DecidableEq E] in
theorem zeroFirstY : spinAvg (fun σ => g.fieldWeight D f 1 0 σ * fieldY D f σ) = 0 := by
  simp only [fieldY, avg_sum_insertion, avg_scale_insertion, g.zeroFirst, mul_zero,
    Finset.sum_const_zero]

theorem zeroSecond :
    spinAvg (fun σ => g.fieldWeight D f 1 0 σ * fieldY D f σ ^ 2) =
      spinAvg (g.fieldWeight D f 1 0) * bilinearSum D f (g.corr D) := by
  have hsq (σ : V → Bool) :
      fieldY D f σ ^ 2 = bilinearSum D f (fun a b => DSS.sgn (σ a) * DSS.sgn (σ b)) := by
    rw [fieldY, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [hsq, bilinearSum, avg_sum_insertion]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [avg_scale_insertion, zeroPair g f D a b ha hb, mul_left_comm]

theorem zeroFourth :
    spinAvg (fun σ => g.fieldWeight D f 1 0 σ * fieldY D f σ ^ 4) =
      spinAvg (g.fieldWeight D f 1 0) * g.fourthMoment D D f := by
  have hpow (σ : V → Bool) :
      fieldY D f σ ^ 4 = quartetSum D f (fun a b c d =>
        DSS.sgn (σ a) * DSS.sgn (σ b) * DSS.sgn (σ c) * DSS.sgn (σ d)) :=
    (quartetSum_prod D f (fun i => DSS.sgn (σ i))).symm
  simp only [hpow, fourthMoment, quartetSum, avg_sum_insertion]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [avg_scale_insertion, zeroQuartet, mul_left_comm]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
