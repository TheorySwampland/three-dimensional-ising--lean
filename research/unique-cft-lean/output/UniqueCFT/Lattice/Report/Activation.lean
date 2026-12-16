module

public import UniqueCFT.Lattice.Report.Calibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Append a calibration bit without altering any old letter statistic.
A second and a fourth moment together with one summed covariance bound
suffice for the finite test at a given gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {I O A B : Type*} [Fintype B] {cell : I → O}

/-- Indicator of the auxiliary bit, with all other slots unobserved. -/
def bit (z : B × Bool) : ℝ := if z.2 then 1 else 0

theorem bit_mean (p : Law B) (x : ℝ) :
    (p.pair (Bit.law x)).mean bit = Bit.probability x := by
  refine (p.pair_right (Bit.law x) (fun b => if b then (1 : ℝ) else 0)).trans ?_
  simp [Law.mean, Bit.law]

namespace Update

/-- Attach the bit to a primary update. The signal is required to
read only active inputs of that same block. -/
def appendBit (U : Update cell A B) (V : O → (I → A) → ℝ)
    (hv : ∀ k, Reads (U.active k) (V k)) (t : ℝ) : Update cell A (B × Bool) where
  active := U.active
  owner := U.owner
  rule k x := (U.rule k x).pair (Bit.law (Real.exp t * V k x))
  local_rule k x y h := by rw [U.local_rule k x y h, hv k x y h]

theorem appendBit_floor (U : Update cell A B) (V : O → (I → A) → ℝ)
    (hv : ∀ k, Reads (U.active k) (V k)) (t : ℝ) (k : O) (x : I → A) (z : B × Bool)
    {m : ℝ} (hu : m ≤ (U.rule k x).mass z.1) :
    m / 4 ≤ ((U.appendBit V hv t).rule k x).mass z := by
  rw [div_eq_mul_one_div]
  exact mul_le_mul hu (Bit.floor _ z.2) (by norm_num) ((U.rule k x).positive _).le

theorem appendBit_main (U : Update cell A B) (V : O → (I → A) → ℝ)
    (hv : ∀ k, Reads (U.active k) (V k)) (t : ℝ) (k : O) (x : I → A) (f : B → ℝ) :
    ((U.appendBit V hv t).rule k x).mean (fun z => f z.1) = (U.rule k x).mean f :=
  Law.pair_left _ _ _

variable [Fintype A]
  {K : I → Instrument A} {ν : ProbabilityMeasure SpinConfiguration} {a : A}
  {U : ℝ → Update cell A B} {k : O} {s : Finset O} {y : O → B} {f : B → ℝ}

/-- A response identity, two moments in the finite posterior and one
bound on the summed residual. In particular, the individual scores
need not all be small. -/
theorem finiteTest_of_bit {J : Finset I} (hc : Covers U s k J) {t : ℝ}
    (V : (↥J → A) → ℝ)
    (hbit : ∀ u x, (((U u).compile J a).law k x).mean f = Bit.probability (Real.exp u * V x))
    (S : O → (↥J → A) → ℝ)
    (hscore : ∀ j ∈ s, ∀ x, HasDerivAt (fun u => (((U u).compile J a).law j x).mass (y j))
      ((((U t).compile J a).law j x).mass (y j) * S j x) t)
    {low err R : ℝ} (hR : 0 < R)
    (hmoment : let q := posteriorAt K ν a U y J s t
      low ≤ Real.exp (-R) / 2 * (q.mean (fun x => (Real.exp t * V x) ^ 2) -
        q.mean (fun x => (Real.exp t * V x) ^ 4) / R))
    (hcov : let q := posteriorAt K ν a U y J s t
      |∑ j ∈ s, q.covariance (fun x => Bit.probability (Real.exp t * V x)) (S j)| ≤ err) :
    FiniteTest K ν a U y f s k t low (1 / 2) err := by
  refine ⟨J, fun x => Bit.response (Real.exp t * V x), S, hc, ?_, hscore, ?_, ?_⟩
  · intro x
    simp_rw [hbit]
    exact Bit.hasDerivAt_gain _ _
  · exact ⟨hmoment.trans (Bit.mean_response_lower _ _ hR),
      Law.mean_le _ fun x => (Bit.response_bounds _).2⟩
  · simp_rw [hbit]
    exact hcov

end Update
end UniqueCFT.Report
end
