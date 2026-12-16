module

public import UniqueCFT.Lattice.Erasure.Record
public import UniqueCFT.Lattice.Erasure.Expansion

/-!
# Decomposition of a common field into signed agreement sites

At an agreement site the field weight has a base factor exp(-2|h|)
and a nonnegative excess if the spin has the preferred color. Expand
the product over those excess terms. Only the chosen sites are pinned.
The base factor on the remaining sites is already a ferromagnetic
interlayer interaction after reversing the second replica.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Graph
open UniqueCFT.Mixing UniqueCFT.Mirror

variable {V E : Type}

/-- A penalty on agreement sites, in doubled-coupling units. -/
def penalty (k : V → ℝ) (S : Finset V) : ℝ := Real.exp (-2 * ∑ v ∈ S, k v)

theorem penalty_pos (k : V → ℝ) (S : Finset V) : 0 < penalty k S := Real.exp_pos _

theorem penalty_antitone {k : V → ℝ} (hk : 0 ≤ k) : Antitone (penalty k) := by
  intro S T h
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hk i)) (by norm_num))

theorem penalty_union [DecidableEq V] (k : V → ℝ) {R U : Finset V} (hd : Disjoint R U) :
    penalty k (R ∪ U) = penalty k R * penalty k U := by
  simp only [penalty, Finset.sum_union hd, mul_add, Real.exp_add]

theorem penalty_add (k l : V → ℝ) (S : Finset V) :
    penalty (k + l) S = penalty k S * penalty l S := by
  simp only [penalty, Pi.add_apply, Finset.sum_add_distrib, mul_add, Real.exp_add]

variable (h : V → ℝ)

/-- Preferred color of the field. The choice at a zero field is immaterial. -/
def preferred (v : V) : Bool := decide (0 ≤ h v)

/-- Positive coefficient of a term in the finite expansion. -/
def charge (A : Finset V) : ℝ := ∏ v ∈ A, (Real.exp (4 * |h v|) - 1)

theorem charge_nonneg (A : Finset V) : 0 ≤ charge h A :=
  Finset.prod_nonneg fun v _ => sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))

theorem charge_support {A : Finset V} (ha : charge h A ≠ 0) {v : V} (hv : v ∈ A) :
    h v ≠ 0 := by
  intro hz
  apply ha
  exact Finset.prod_eq_zero hv (by simp [hz])

private theorem split_field (σ : V → Bool) (v : V) :
    Real.exp (2 * h v * DSS.sgn (σ v)) =
      Real.exp (-2 * |h v|) *
        ((if σ v = preferred h v then Real.exp (4 * |h v|) - 1 else 0) + 1) := by
  by_cases hh : 0 ≤ h v
  · cases hv : σ v <;> simp [preferred, hh, abs_of_nonneg hh, DSS.sgn, ← Real.exp_add]
    ring
  · cases hv : σ v <;> simp [preferred, hh, abs_of_neg (lt_of_not_ge hh), DSS.sgn, ← Real.exp_add]
    ring

private theorem fieldFactor_expand (S : Finset V) (σ : V → Bool) :
    fieldFactor h S σ = penalty |h| S *
      ∑ A ∈ S.powerset, charge h A * (if colors A (preferred h) σ then 1 else 0) := by
  rw [fieldFactor, Real.exp_sum]
  simp_rw [split_field]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Finset.prod_add_one]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun A _ => ?_)
  rw [Finset.prod_ite_zero]
  by_cases hc : colors A (preferred h) σ
  · rw [ite_eq_left hc, ite_eq_left (show ∀ i ∈ A, σ i = preferred h i from hc), mul_one]
    rfl
  · rw [ite_eq_right hc, ite_eq_right (show ¬∀ i ∈ A, σ i = preferred h i from hc), mul_zero]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (g : Graph V E)

omit [DecidableEq E] in
private theorem fieldZ_powerset (S : Finset V) :
    fieldZ g h S = ∑ A ∈ S.powerset, charge h A * penalty |h| S *
      fkWiredZ (doubled g) S (colors A (preferred h)) := by
  simp only [fieldZ, fieldFactor_expand, fkWiredZ, weight_eq, spinAvg, Finset.mul_sum,
    Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- All terms can be indexed by a common powerset because colorTest
vanishes when the pins are not in the selected agreement graph. -/
theorem fieldZ_expand (S : Finset V) :
    fieldZ g h S = ∑ A ∈ Finset.univ.powerset, charge h A * penalty |h| S *
      colorTest (doubled g) A (preferred h) S (fun _ => 1) := by
  have he : Finset.univ.powerset.filter (· ⊆ S) = S.powerset := by ext; simp
  simp only [colorTest_one, mul_ite, mul_zero]
  rw [← Finset.sum_filter, he]
  exact fieldZ_powerset h g S

end UniqueCFT.Erasure

end
