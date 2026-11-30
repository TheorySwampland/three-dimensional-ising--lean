module

public import NonzeroQFT.Griffiths
public import NonzeroQFT.TorusBoundaryComparisonData
import NonzeroQFT.TorusBoundaryComparisonSpin

/-! Fixed interaction labels for finite Ising boxes with arbitrary exterior signs. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- An interior base site, a coordinate, and a choice of positive or negative neighbor.
The negative slot is assigned zero coupling when it would duplicate an interior bond. -/
abbrev BoxExteriorBond (r : ℕ) := ↥(box r) × (Fin 3 × Bool)

/-- The neighbor associated with an elementary exterior-box interaction. -/
def boxExteriorNeighbor {r : ℕ} (e : BoxExteriorBond r) : Site :=
  if e.2.2 then e.1.val + Pi.single e.2.1 1 else e.1.val - Pi.single e.2.1 1

/-- Each interaction contributes one interior spin, or two if both endpoints are inside. -/
def boxExteriorExponents (r : ℕ) (e : BoxExteriorBond r) : ↥(box r) → ℕ :=
  Pi.single e.1 1 +
    if h : boxExteriorNeighbor e ∈ box r then Pi.single ⟨boxExteriorNeighbor e, h⟩ 1 else 0

/-- An exterior spin is absorbed into its boundary coupling. Interior negative slots
have zero coupling, so the positive slots count each interior bond once. -/
def boxExteriorCoupling (r : ℕ) (β : ℝ) (b : Site → ℝ) (e : BoxExteriorBond r) : ℝ :=
  β * if boxExteriorNeighbor e ∈ box r then (if e.2.2 then 1 else 0) else b (boxExteriorNeighbor e)

private theorem finiteSpin_monomial_single {V : Type*} [Fintype V] [DecidableEq V]
    (σ : V → Bool) (x : V) : FiniteSpin.monomial (Pi.single x 1) σ = FiniteSpin.sign (σ x) := by
  rw [FiniteSpin.monomial, Finset.prod_eq_single x]
  · simp
  · intro y _ hy
    simp [Pi.single_eq_of_ne hy]
  · simp

private theorem boxExteriorCoupling_mul_monomial {r : ℕ} (β : ℝ) (b : Site → ℝ)
    (σ : BoxConfig r) (e : BoxExteriorBond r) :
    boxExteriorCoupling r β b e * FiniteSpin.monomial (boxExteriorExponents r e) σ =
      β * (boxExteriorSpin r b σ e.1.val *
        (if e.2.2 then boxExteriorSpin r b σ (boxExteriorNeighbor e)
         else if boxExteriorNeighbor e ∈ box r then 0
         else boxExteriorSpin r b σ (boxExteriorNeighbor e))) := by
  have hx := e.1.property
  by_cases hy : boxExteriorNeighbor e ∈ box r <;> cases hdir : e.2.2 <;>
    simp [boxExteriorCoupling, boxExteriorExponents, boxExteriorSpin, hdir, hx, hy,
      FiniteSpin.monomial_add, finiteSpin_monomial_single, FiniteSpin.sign]

/-- The real boundary weight agrees with the finite-spin monomial weight on one common
interaction set for every exterior field. -/
theorem boxExteriorWeight_eq_boltzmann (r : ℕ) (β : ℝ) (b : Site → ℝ) (σ : BoxConfig r) :
    boxExteriorWeight r β b σ =
      FiniteSpin.boltzmann (Finset.univ : Finset (BoxExteriorBond r))
        (boxExteriorExponents r) (boxExteriorCoupling r β b) σ := by
  unfold boxExteriorWeight FiniteSpin.boltzmann
  apply congrArg Real.exp
  simp only [boxExteriorCoupling_mul_monomial, Fintype.sum_prod_type, Fintype.sum_bool,
    boxExteriorNeighbor, ↓reduceIte, Bool.false_eq_true, Finset.mul_sum, mul_add, Finset.sum_add_distrib]

/-- Every spin-monomial expectation agrees with the common finite interaction model. -/
theorem boxExteriorExpectation_eq_finiteSpin (r : ℕ) (β : ℝ) (b : Site → ℝ)
    (p : ↥(box r) → ℕ) :
    boxExteriorExpectation r β b (FiniteSpin.monomial p) =
      FiniteSpin.expectation (Finset.univ : Finset (BoxExteriorBond r))
        (boxExteriorExponents r) (boxExteriorCoupling r β b) p := by
  unfold boxExteriorExpectation FiniteSpin.expectation FiniteSpin.numerator
  simp_rw [boxExteriorWeight_eq_boltzmann, FiniteSpin.monomial_zero, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

/-- In particular each interior one-spin expectation is a singleton monomial. -/
theorem boxExteriorExpectation_spin_eq (r : ℕ) (β : ℝ) (b : Site → ℝ) (x : ↥(box r)) :
    boxExteriorExpectation r β b (fun σ => boxExteriorSpin r b σ x.val) =
      FiniteSpin.expectation (Finset.univ : Finset (BoxExteriorBond r))
        (boxExteriorExponents r) (boxExteriorCoupling r β b) (Pi.single x 1) := by
  rw [← boxExteriorExpectation_eq_finiteSpin]
  congr 1
  funext σ
  simp [boxExteriorSpin, x.property, finiteSpin_monomial_single, FiniteSpin.sign]

/-- The all-plus exterior bounds the absolute value of every coupling, including
the zero slots and exterior bonds of the common interaction set. -/
theorem abs_boxExteriorCoupling_le_plus (r : ℕ) {β : ℝ} (hβ : 0 ≤ β) (b : Site → ℝ)
    (hb : ∀ x ∉ box r, |b x| ≤ 1) (e : BoxExteriorBond r) :
    |boxExteriorCoupling r β b e| ≤ boxExteriorCoupling r β (fun _ => 1) e := by
  by_cases hy : boxExteriorNeighbor e ∈ box r
  · cases hdir : e.2.2 <;> simp [boxExteriorCoupling, hy, hdir, abs_of_nonneg hβ]
  · have h := mul_le_mul_of_nonneg_left (hb _ hy) hβ
    simpa [boxExteriorCoupling, hy, abs_mul, abs_of_nonneg hβ] using h

/-- All-plus boundary conditions dominate the absolute expectation of every interior
spin monomial for exterior spins of absolute value at most one. -/
theorem abs_boxExteriorExpectation_monomial_le_plusWeight (r : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (b : Site → ℝ) (hb : ∀ x ∉ box r, |b x| ≤ 1) (p : ↥(box r) → ℕ) :
    |boxExteriorExpectation r β b (FiniteSpin.monomial p)| ≤
      boxExpectation r β .plus (FiniteSpin.monomial p) := by
  rw [← boxExteriorExpectation_one, boxExteriorExpectation_eq_finiteSpin,
    boxExteriorExpectation_eq_finiteSpin]
  exact FiniteSpin.abs_expectation_le_of_abs_coupling_le Finset.univ (boxExteriorExponents r)
    (boxExteriorCoupling r β b) (boxExteriorCoupling r β (fun _ => 1))
    (fun e _ => abs_boxExteriorCoupling_le_plus r hβ b hb e) p

/-- For an interior site, the magnitude of its conditional magnetization is bounded
by the magnetization with all-plus exterior spins. -/
theorem abs_boxExteriorExpectation_le_plusWeight (r : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (b : Site → ℝ) (hb : ∀ x ∉ box r, |b x| ≤ 1) (x : ↥(box r)) :
    |boxExteriorExpectation r β b (fun σ => boxExteriorSpin r b σ x.val)| ≤
      boxExpectation r β .plus (fun σ => localSpin .plus σ x.val) := by
  have hplus := boxExteriorExpectation_spin_eq r β (fun _ => 1) x
  simp only [boxExteriorSpin_one, boxExteriorExpectation_one] at hplus
  rw [boxExteriorExpectation_spin_eq r β b x, hplus]
  exact FiniteSpin.abs_expectation_le_of_abs_coupling_le Finset.univ (boxExteriorExponents r)
    (boxExteriorCoupling r β b) (boxExteriorCoupling r β (fun _ => 1))
    (fun e _ => abs_boxExteriorCoupling_le_plus r hβ b hb e) (Pi.single x 1)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
