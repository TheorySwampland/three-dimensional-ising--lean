module

public import UniqueCFT.Lattice.Report.Step

/-! A report step on the full lattice, with an arbitrary finite set of
active inputs in each coarse cell. Any finite coarse calculation can
be compiled to a finite fine-table calculation. No boundary law for
the omitted letters is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {I O A B : Type*} [Fintype A] [Fintype B]

/-- A full-lattice rule. Each fine entry has a unique owner and may
appear among the active inputs of that cell only. -/
structure Update (cell : I → O) (A B : Type*) [Fintype B] where
  active : O → Finset I
  owner : ∀ k, ∀ i ∈ active k, cell i = k
  rule : O → (I → A) → Law B
  local_rule : ∀ k x y, (∀ i ∈ active k, x i = y i) → rule k x = rule k y

namespace Update

variable {cell : I → O} (T : Update cell A B) (K : I → Instrument A)

/-- Fill unqueried entries by a fixed reference letter. -/
def fill (J : Finset I) (a : A) (x : ↥J → A) : I → A :=
  fun i => if hi : i ∈ J then x ⟨i, hi⟩ else a

/-- A finite version of the coarse rule, retaining all output indices. -/
def compile (J : Finset I) (a : A) : BlockRule (fun i : ↥J => cell i.val) A B where
  law k x := T.rule k (fill J a x)
  respects k x y h := by
    apply T.local_rule
    intro i hi
    by_cases hj : i ∈ J
    · simpa only [fill, dite_eq_left hj] using h ⟨i, hj⟩ (T.owner k i hi)
    · simp [fill, hj]

/-- One full step. Only finitely many microscopic sites occur for each
output, even when the collection of all output cells is infinite. -/
def next (a : A) (k : O) : Instrument B :=
  (T.compile (T.active k) a).output (fun i => K i.val) k

theorem next_lower (a : A) (k : O) (b : B) {m : ℝ} (h : ∀ x, m ≤ (T.rule k x).mass b)
    (σ : SpinConfiguration) : m ≤ ((T.next K a k).kernel σ).mass b :=
  (T.compile (T.active k) a).output_lower _ k b (fun x => h (fill _ a x)) σ

theorem next_sites (a : A) (k : O) {x : Site} (hx : x ∈ (T.next K a k).sites) :
    ∃ i ∈ T.active k, x ∈ (K i).sites := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  exact ⟨i.val, i.property, hi⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Compute the output probability by integrating against all fine
randomizations at a fixed spin configuration. -/
theorem compile_integral (a : A) (J : Finset I) {k : O} (hk : T.active k ⊆ J)
    (σ : SpinConfiguration) (b : B) :
    ((((T.compile J a).output (fun i => K i.val)) k).kernel σ).mass b =
      ∫ x, (T.rule k x).mass b ∂Instrument.conditional K σ := by
  let f := fun x : ↥J → A => (T.rule k (fill J a x)).mass b
  have he : (fun x => (T.rule k x).mass b) = fun x => f (J.restrict x) := by
    funext x
    apply congrArg (fun p : Law B => p.mass b)
    apply T.local_rule
    intro i hi
    simp [fill, hk hi]
  rw [he, Instrument.conditional,
    integral_restrict_infinitePi (X := fun _ : I => A) (s := J) _
      (measurable_of_finite f).aestronglyMeasurable,
    ← Law.array_measure, Law.integral_eq_mean]
  rfl

/-- The finite computation uses the same effective kernel for every
sufficiently large input region and every choice of default letters. -/
theorem compile_kernel (a a' : A) (J : Finset I) {k : O} (hk : T.active k ⊆ J)
    (σ : SpinConfiguration) :
    (((T.compile J a).output (fun i => K i.val)) k).kernel σ = (T.next K a' k).kernel σ := by
  ext b
  exact (T.compile_integral K a J hk σ b).trans
    (T.compile_integral K a' (T.active k) (Finset.Subset.refl _) σ b).symm

/-- All inputs needed for a finite observation, counted only once. -/
def inputs (s : Finset O) : Finset I := s.biUnion T.active

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem subset_inputs {s : Finset O} {k : O} (hk : k ∈ s) :
    T.active k ⊆ T.inputs s :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨k, hk, hi⟩

theorem likelihood_compile (a a' : A) {J : Finset I} {s : Finset O} (hs : T.inputs s ⊆ J)
    (y : O → B) :
    Instrument.likelihood (T.next K a') s y =
      Instrument.likelihood ((T.compile J a).output (fun i => K i.val)) s y := by
  funext σ
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [T.compile_kernel K a a' J ((T.subset_inputs hk).trans hs)]

/-- Exact finite-dimensional formula for the conditional probability
of one output given a finite record of other outputs. -/
theorem next_conditioned (ν : ProbabilityMeasure SpinConfiguration) (a a' : A)
    {J : Finset I} {s : Finset O} (hs : T.inputs s ⊆ J) {k : O} (hk : k ∉ s)
    (hc : T.active k ⊆ J) (y : O → B) (b : B) :
    (Instrument.conditioned (T.next K a') ν s y (T.next K a' k)).mass b =
      (((Instrument.array (fun i : ↥J => K i.val)).law ν).observed (T.compile J a).law s y).mean
        (fun x => ((T.compile J a).law k x).mass b) := by
  rw [← (T.compile J a).conditioned_output _ ν s y hk b]
  simp only [Instrument.conditioned, T.likelihood_compile K a a' hs, T.compile_kernel K a a' J hc]

end Update
end UniqueCFT.Report
end
