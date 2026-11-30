module

public import NonzeroQFT.Griffiths
public import NonzeroQFT.CurrentSwitching

/-! The high-temperature expansion for the finite zero-field Gibbs measure on
a multigraph with labeled edges. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

open scoped BigOperators
open Classical

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- An edge contributes one spin at each endpoint, with multiplicity. -/
def edgeExponents (left right : E → V) (e : E) : V → ℕ :=
  Pi.single (left e) 1 + Pi.single (right e) 1

variable [Fintype E]

/-- The odd-degree boundary of an edge subset. -/
def binaryBoundary (left right : E → V) (A : Finset E) : V → ZMod 2 :=
  Current.boundary left right (fun e => if e ∈ A then 1 else 0)

theorem binaryBoundary_eq_sum (left right : E → V) (A : Finset E) :
    binaryBoundary left right A = ∑ e ∈ A, (Current.vertex (left e) + Current.vertex (right e)) := by
  funext v
  simp only [binaryBoundary, Current.boundary, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.sum_apply, Pi.add_apply]
  rw [Finset.filter_mem_eq_of_subset (Finset.subset_univ A)]

theorem binaryBoundary_empty (left right : E → V) :
    binaryBoundary left right ∅ = 0 := by
  rw [binaryBoundary_eq_sum, Finset.sum_empty]

private theorem binaryBoundary_eq_cast (left right : E → V) (A : Finset E) :
    binaryBoundary left right A = fun v => ((∑ e ∈ A, edgeExponents left right e v : ℕ) : ZMod 2) := by
  rw [binaryBoundary_eq_sum]
  ext v
  simp only [Finset.sum_apply, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [edgeExponents, Current.vertex, Pi.single_apply, apply_ite (Nat.cast : ℕ → ZMod 2)]

/-- The high-temperature graph sum with prescribed odd-degree boundary. -/
def highTemperatureSum (left right : E → V) (S : Finset E) (β : ℝ) (q : V → ZMod 2) : ℝ :=
  ∑ A ∈ S.powerset.filter (fun A => binaryBoundary left right A = q), Real.tanh β ^ A.card

variable [Fintype V]

private theorem sum_monomial_add_eq (p q : V → ℕ) :
    (∑ σ : V → Bool, monomial (p + q) σ) =
      if (fun v => (p v : ZMod 2)) = (fun v => (q v : ZMod 2))
      then (2 : ℝ) ^ Fintype.card V else 0 := by
  have hParity : ((fun v => (p v : ZMod 2)) = (fun v => (q v : ZMod 2))) ↔
      ∀ v, Even (p v + q v) := by
    rw [funext_iff]
    simp only [ZMod.natCast_eq_natCast_iff', Nat.even_iff]
    constructor <;> intro h v <;> have hv := h v <;> omega
  rw [if_congr hParity rfl rfl]
  unfold monomial
  rw [← Fintype.prod_sum (κ := fun _ : V => Bool) (fun v b => sign b ^ (p + q) v)]
  by_cases h : ∀ v, Even (p v + q v)
  · rw [ite_eq_left h]
    calc
      (∏ v, ∑ b : Bool, sign b ^ (p + q) v) = ∏ _ : V, (2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro v _
        norm_num [Pi.add_apply, Fintype.sum_bool, sign, (h v).neg_one_pow]
      _ = _ := by simp
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ := not_forall.mp h
    have hvOdd : Odd (p v + q v) := (Nat.even_or_odd _).resolve_left hv
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    norm_num [Pi.add_apply, Fintype.sum_bool, sign, hvOdd.neg_one_pow]

omit [DecidableEq E] [Fintype E] in
private theorem boltzmann_eq_powerset (left right : E → V) (S : Finset E) (β : ℝ)
    (σ : V → Bool) :
    boltzmann S (edgeExponents left right) (fun _ => β) σ =
      Real.cosh β ^ S.card * ∑ A ∈ S.powerset,
        Real.tanh β ^ A.card * monomial (∑ e ∈ A, edgeExponents left right e) σ := by
  have hfactor (e : E) : Real.exp (β * monomial (edgeExponents left right e) σ) =
      Real.cosh β * (1 + Real.tanh β * monomial (edgeExponents left right e) σ) := by
    rw [exp_mul_monomial, Real.tanh_eq_sinh_div_cosh]
    field_simp [ne_of_gt (Real.cosh_pos β)]
  unfold boltzmann
  simp only [Real.exp_sum, hfactor, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_one_add]
  congr 1
  exact Finset.sum_congr rfl fun A _ => by rw [monomial_sum, Finset.prod_mul_distrib, Finset.prod_const]

private theorem numerator_eq_highTemperatureSum (left right : E → V) (S : Finset E)
    (β : ℝ) (p : V → ℕ) :
    numerator S (edgeExponents left right) (fun _ => β) p =
      (Real.cosh β ^ S.card * (2 : ℝ) ^ Fintype.card V) *
        highTemperatureSum left right S β (fun v => (p v : ZMod 2)) := by
  calc
    _ = Real.cosh β ^ S.card * ∑ A ∈ S.powerset, Real.tanh β ^ A.card *
          ∑ σ : V → Bool, monomial ((∑ e ∈ A, edgeExponents left right e) + p) σ := by
      simp only [numerator, boltzmann_eq_powerset, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum]
      simp only [monomial_add]
    _ = _ := by
      unfold highTemperatureSum
      rw [mul_assoc, Finset.sum_filter]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      simp only [sum_monomial_add_eq, binaryBoundary_eq_cast, Finset.sum_apply]
      split
      · ring
      · simp [*]

/-- A finite zero-field Gibbs moment is a ratio of two high-temperature graph sums. -/
theorem expectation_eq_highTemperatureSum (left right : E → V) (S : Finset E)
    (β : ℝ) (p : V → ℕ) :
    expectation S (edgeExponents left right) (fun _ => β) p =
      highTemperatureSum left right S β (fun v => (p v : ZMod 2)) /
        highTemperatureSum left right S β 0 := by
  unfold expectation
  rw [numerator_eq_highTemperatureSum, numerator_eq_highTemperatureSum]
  simp only [Pi.zero_apply, Nat.cast_zero, ← Pi.zero_def]
  exact mul_div_mul_left _ _ (by positivity)

omit [Fintype V] in
/-- The sourceless high-temperature graph sum is positive at ferromagnetic couplings. -/
theorem highTemperatureSum_pos (left right : E → V) (S : Finset E) {β : ℝ} (hβ : 0 ≤ β) :
    0 < highTemperatureSum left right S β 0 := by
  have hTanh : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hβ) (Real.cosh_pos β).le
  unfold highTemperatureSum
  calc
    0 < Real.tanh β ^ (∅ : Finset E).card := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun A : Finset E => Real.tanh β ^ A.card)
      (fun A _ => pow_nonneg hTanh A.card) (by simp [binaryBoundary_empty])

end ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
