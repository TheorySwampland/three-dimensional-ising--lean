module

public import UniqueCFT.Lattice.Report.Condition
public import UniqueCFT.Lattice.Report.Influence
public import UniqueCFT.Lattice.Report.Score
import Mathlib.Algebra.BigOperators.Field

/-! Exact stochastic block updates. Conditional on a spin sample, disjoint
coarse rules still use independent randomness after averaging the fine
letters. The fine distribution is the true marginal of the original spin
state, and all output conditioning is by finite exterior records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.BlockRule

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {I O A B : Type*} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
  {cell : I → O} (T : BlockRule cell A B) (K : I → Instrument A)

/-- Each output lists only the fine inputs in its own block. -/
def block (cell : I → O) (k : O) : Finset I := Finset.univ.filter fun i => cell i = k

omit [Fintype A] [DecidableEq I] in
theorem reads_mass (k : O) (b : B) :
    Reads (block cell k) (fun x => (T.law k x).mass b) := by
  intro x y h
  exact congrArg (fun p : Law B => p.mass b) (T.respects k x y fun i hi =>
    h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))

/-- One step of the physical instrument recursion, with the original
spin support retained explicitly. -/
def output (k : O) : Instrument B where
  sites := (block cell k).biUnion fun i => (K i).sites
  kernel σ := ((Instrument.array K).kernel σ).bind (T.law k)
  locality b := Instrument.array_local K (T.reads_mass k b)

theorem output_lower (k : O) (b : B) {m : ℝ} (h : ∀ x, m ≤ (T.law k x).mass b)
    (σ : SpinConfiguration) : m ≤ ((T.output K k).kernel σ).mass b :=
  ((Instrument.array K).kernel σ).le_mean h

/-- A whole record likelihood as a function of the sampled fine table. -/
def probability (s : Finset O) (a : O → B) (x : I → A) : ℝ :=
  ∏ k ∈ s, (T.law k x).mass (a k)

omit [Fintype A] [DecidableEq I] in
theorem reads_probability (s : Finset O) (a : O → B) :
    Reads (Finset.univ.filter fun i => cell i ∈ s) (T.probability s a) := by
  intro x y h
  refine Finset.prod_congr rfl fun k hk => congrArg (fun p : Law B => p.mass (a k))
    (T.respects k x y ?_)
  exact fun i hi => h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hk⟩)

theorem output_joint (s : Finset O) (a : O → B) {k : O} (hk : k ∉ s)
    (b : B) (σ : SpinConfiguration) :
    ((Instrument.array K).kernel σ).mean (fun x => T.probability s a x * (T.law k x).mass b) =
      ((Instrument.array K).kernel σ).mean (T.probability s a) *
        ((T.output K k).kernel σ).mass b := by
  apply Law.array_disjoint (T.reads_probability s a) (T.reads_mass k b)
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  exact hk ((Finset.mem_filter.mp hi').2 ▸ (Finset.mem_filter.mp hi).2)

theorem output_probability (s : Finset O) (a : O → B) (σ : SpinConfiguration) :
    ((Instrument.array K).kernel σ).mean (T.probability s a) =
      Instrument.likelihood (T.output K) s a σ := by
  induction s using Finset.induction_on with
  | empty =>
    have he : T.probability ∅ a = fun _ => 1 := by funext x; simp [probability]
    simp [he, Instrument.likelihood]
  | @insert k s hk ih =>
    have he : T.probability (insert k s) a =
        fun x => T.probability s a x * (T.law k x).mass (a k) := by
      funext x
      rw [probability, probability, Finset.prod_insert hk, mul_comm]
    rw [he, T.output_joint K s a hk, ih, Instrument.likelihood, Instrument.likelihood,
      Finset.prod_insert hk, mul_comm]

variable (ν : ProbabilityMeasure SpinConfiguration)

/-- Every finite coarse likelihood agrees with sampling the actual
fine table followed by the finite rule. -/
theorem mean_probability (s : Finset O) (a : O → B) :
    ((Instrument.array K).law ν).mean (T.probability s a) =
      ∫ σ, Instrument.likelihood (T.output K) s a σ ∂ν.toMeasure := by
  rw [Instrument.law_mean]
  simp_rw [T.output_probability K s a]

/-- Conditional probability at a coarse site computed exclusively from
the fine alphabet distribution and the coarse rules. -/
theorem conditioned_output (s : Finset O) (a : O → B) {k : O} (hk : k ∉ s) (b : B) :
    (Instrument.conditioned (T.output K) ν s a (T.output K k)).mass b =
      (((Instrument.array K).law ν).observed T.law s a).mean
        (fun x => (T.law k x).mass b) := by
  rw [Law.observed, Law.tilt_mean]
  change _ = ((Instrument.array K).law ν).mean (fun x => T.probability s a x *
    (T.law k x).mass b) / ((Instrument.array K).law ν).mean (T.probability s a)
  rw [T.mean_probability K ν s a, Instrument.law_mean]
  simp_rw [T.output_joint K s a hk b, T.output_probability K s a]
  rfl

/-- The derivative identity at the actual finite exterior probability.
Only ordinary finite derivatives of the output rules occur. -/
theorem conditioned_derivative (U : ℝ → BlockRule cell A B) (s : Finset O) (a : O → B)
    {k : O} (hk : k ∉ s) (b : B) {t : ℝ} {D : (I → A) → ℝ} {S : O → (I → A) → ℝ}
    (hcenter : ∀ x, HasDerivAt (fun u => ((U u).law k x).mass b) (D x) t)
    (hscore : ∀ j ∈ s, ∀ x, HasDerivAt (fun u => ((U u).law j x).mass (a j))
      (((U t).law j x).mass (a j) * S j x) t) :
    let q := ((Instrument.array K).law ν).observed (U t).law s a
    HasDerivAt (fun u => (Instrument.conditioned ((U u).output K) ν s a
      ((U u).output K k)).mass b)
      (q.mean D + ∑ j ∈ s, q.covariance (fun x => ((U t).law k x).mass b) (S j)) t := by
  simp_rw [fun u => (U u).conditioned_output K ν s a hk b]
  exact Law.hasDerivAt_observed _ s a (T := fun u => (U u).law) hscore hcenter

end UniqueCFT.Report.BlockRule
end
