module

public import UniqueCFT.Lattice.Report.Collar.Square
public import UniqueCFT.Lattice.Transfer.Limit
import Mathlib.Tactic.Positivity

/-! Evaluate finite randomized readings on independent critical copies
without enlarging the coupling by the private report coins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open Instrument (observedDensity)
open Entropy.Transfer (density Draw row_pair col_pair)
open Filter
open scoped Topology

variable {U V Ω : Type*} [Fintype U] [Fintype V]
    (ν : CriticalState) (P : Instrument U) (Q : Instrument V)
    {S T : Finset Site}

/-- Average the observed likelihood ratio over the two private coins. -/
def projected (S T : Finset Site) (s : Pattern S) (t : Pattern T) : ℝ :=
  (separate (P.given ν S) (Q.given ν T) (s,t)).mean (observedDensity ν P Q)

theorem given_read (hs : P.sites ⊆ S) (σ : SpinConfiguration) :
    P.given ν S (readPattern S σ) = P.kernel σ := by
  ext u
  apply mul_left_cancel₀ (pattern_positive ν (readPattern S σ)).ne'
  have he := P.given_mass ν (readPattern S σ) u
  change ν.val.toMeasure.real (cylinder (readPattern S σ)) *
    (P.given ν S (readPattern S σ)).mass u =
      P.jointPattern ν u (readPattern S σ) at he
  rw [he, joint_local ν P hs, local_mass P hs (readPattern S σ) u (σ := σ) rfl]

theorem projected_read (hp : P.sites ⊆ S) (hq : Q.sites ⊆ T) (σ τ : SpinConfiguration) :
    projected ν P Q S T (readPattern S σ) (readPattern T τ) =
      ∑ z : U × V, (P.kernel σ).mass z.1 * (Q.kernel τ).mass z.2 *
          observedDensity ν P Q z := by
  rw [projected, separate, given_read ν P hp, given_read ν Q hq]
  rfl

theorem projected_le (hp : P.sites ⊆ S) (hq : Q.sites ⊆ T) {C : ℝ}
    (h : ∀ z, |Report.kernel ν S T z| ≤ C) (s : Pattern S) (t : Pattern T) :
    |projected ν P Q S T s t| ≤ C := by
  unfold projected
  rw [observed_eq_prediction ν P Q hp hq]
  exact Law.abs_mean_bound _ fun _ => Law.abs_mean_bound _ h

theorem density_pair (s : Pattern S) (t : Pattern T) :
    density (pair ν.val S T) s t = Report.kernel ν S T (s,t) := by
  rw [density, row_pair, col_pair]
  rfl

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The deterministic conditional averages cost no more than the mean
square on the probability space containing both coins. -/
theorem projected_dist_sq (D : Draw μ (pair ν.val S T)) :
    dist (D.lift (density (pair ν.val S T))) (D.lift (projected ν P Q S T)) ^ 2 ≤
      squaredError ν P Q S T := by
  rw [Draw.dist_sq, squaredError, Law.pair_mean, Law.mean]
  simp only [density_pair, row_pair, col_pair, Finset.mul_sum, Law.mean]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  let k := separate (P.given ν S) (Q.given ν T) (s,t)
  have h := k.square_mean_le (fun y => Report.kernel ν S T (s,t) - observedDensity ν P Q y)
  rw [Law.mean_sub, Law.mean_const] at h
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h ((microscopic ν T).positive t).le)
    ((microscopic ν S).positive s).le
  rw [mul_left_comm]
  simp only [← Finset.mul_sum]
  exact hh

/-- The actual criterion for the two-copy sequence uses probabilities
of labels on the two sides, with a fixed finite alphabet per tolerance. -/

structure Stable (Z : UniqueCFT.Transfer.Copies μ ν) (P : ℕ → Instrument U)
    (Q : ℕ → Instrument V) where
  left : Ω → U → ℝ
  right : Ω → V → ℝ
  table : U × V → ℝ
  left_limit : ∀ᵐ ω ∂μ, ∀ a, Tendsto
    (fun n => ((P n).kernel (Z.sample n ω).1).mass a) atTop (𝓝 (left ω a))
  right_limit : ∀ᵐ ω ∂μ, ∀ b, Tendsto
    (fun n => ((Q n).kernel (Z.sample n ω).2).mass b) atTop (𝓝 (right ω b))
  table_limit : ∀ z, Tendsto (fun n => observedDensity ν (P n) (Q n) z)
    atTop (𝓝 (table z))

end UniqueCFT.Report.Collar
end
