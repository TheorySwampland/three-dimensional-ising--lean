module

public import UniqueCFT.Lattice.Report.History
public import UniqueCFT.Lattice.Report.Observed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The posterior arising from an observed letter and arbitrary positive
probability exterior information. Its finite formula is characterized by
the actual integral on the infinite spin law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.History

open MeasureTheory QFTModel.Ising3D
open Entropy (Pattern readPattern)
open Entropy.Transfer (pair Separates)
open Mixing (CrossRatioBound)
open scoped Classical

variable {s H B : Finset Site} {A : Type*} [Fintype A] {C : ℝ}
  (ν : CriticalState) (L : History B) (T : Pattern s → Law A) (a : A)

theorem signal_integral (f : Pattern s → ℝ) :
    (microscopic ν s).mean (fun x => L.signal ν s x * f x) =
      ∫ σ, L.weight (readPattern B σ) * f (readPattern s σ) ∂ν.val.toMeasure := by
  rw [Mixing.pattern_pair_integral ν.val s B (fun b x => L.weight b * f x), Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, L.signal_weighted, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- Unnormalized input probability of an observed letter, weighted by
an exterior history on the same spin sample. -/
def evidence (f : Pattern s → ℝ) : ℝ :=
  ∫ σ, L.weight (readPattern B σ) *
    ((T (readPattern s σ)).mass a * f (readPattern s σ)) ∂ν.val.toMeasure

theorem evidence_eq (f : Pattern s → ℝ) :
    L.evidence ν T a f =
      ((microscopic ν s).bind T).mass a *
        ((microscopic ν s).posterior T a).mean (fun x => L.signal ν s x * f x) := by
  rw [evidence, ← L.signal_integral ν (fun x => (T x).mass a * f x), Law.posterior_mean]
  exact congrArg (microscopic ν s).mean (funext fun _ => mul_left_comm _ _ _)

theorem evidence_pos (h : ∀ x, 0 < L.signal ν s x) :
    0 < L.evidence ν T a (fun _ => 1) := by
  rw [evidence_eq]
  simp only [mul_one]
  exact mul_pos ((microscopic ν s).bind T |>.positive a) (Law.mean_pos _ h)

/-- The actual conditional law of the inner spin record. -/
def posterior (h : ∀ x, 0 < L.signal ν s x) : Law (Pattern s) :=
  ((microscopic ν s).posterior T a).tilt (L.signal ν s) h

theorem posterior_mean (h : ∀ x, 0 < L.signal ν s x) (f : Pattern s → ℝ) :
    (L.posterior ν T a h).mean f =
      L.evidence ν T a f / L.evidence ν T a (fun _ => 1) := by
  rw [evidence_eq, evidence_eq, posterior, Law.tilt_mean]
  simp only [mul_one, mul_div_mul_left _ _ (((microscopic ν s).bind T).positive a).ne']

theorem posterior_mass (h : ∀ x, 0 < L.signal ν s x) (x : Pattern s) :
    (L.posterior ν T a h).mass x =
      L.evidence ν T a (fun z => if z = x then 1 else 0) /
        L.evidence ν T a (fun _ => 1) := by
  rw [← L.posterior_mean ν T a h]
  simp [Law.mean]

/-- Every allowed history has a strictly positive likelihood at every
input. The geometry enters only through the separating surface and
its odds bound against the support of the exterior history. -/
theorem positive_of_cut (hs : Separates ν.val s H B) (hc : 0 < C)
    (ho : CrossRatioBound (pair ν.val H B) C) :
    ∀ x, 0 < L.signal ν s x :=
  L.signal_pos ν hc (hs.markov.odds (Entropy.Transfer.pair_nonneg ν.val)
    (Entropy.Transfer.pair_nonneg ν.val) ho)

theorem posterior_distance (hs : Separates ν.val s H B) (hc : 0 < C)
    (ho : CrossRatioBound (pair ν.val H B) C) :
    ((microscopic ν s).posterior T a).distance
        (L.posterior ν T a (L.positive_of_cut ν hs hc ho)) ≤
      C * loss (microscopic ν s) (microscopic ν H) T (kernel ν s H) a := by
  have h := (stochastic_kernel ν s H).distance_pull (microscopic ν s) T a hc
    (L.signal_ratio ν ho) (L.signal_pos ν hc ho)
  simpa only [posterior, ← L.signal_through ν hs] using h

end UniqueCFT.Report.History
end
