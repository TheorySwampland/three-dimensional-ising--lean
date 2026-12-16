module

public import UniqueCFT.Observation.Entropy.Sum
import Mathlib.Tactic.Linarith

/-! Upper limits of microscopic L² norms with variable sample spaces.
Errors are stated with arbitrary slack, avoiding conditional completeness
assumptions on a sequence of norms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter Topology

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- The microscopic L² norm has upper limit at most E. The sample space
and its measure may vary with the microscopic parameter. -/
def LimL2Bound (l : Filter ι) (Γ : ∀ i, Measure (Ω i)) (f : ∀ i, Ω i → ℝ) (E : ℝ) : Prop :=
  ∀ B > E, ∀ᶠ i in l, L2Bound (Γ i) (f i) B

namespace LimL2Bound

variable {l : Filter ι} {Γ : ∀ i, Measure (Ω i)} {f g : ∀ i, Ω i → ℝ} {E B : ℝ}

theorem of_eventually (h : ∀ᶠ i in l, L2Bound (Γ i) (f i) E) : LimL2Bound l Γ f E :=
  fun _ hB => h.mono fun _ hh => hh.mono hB.le

theorem eventually (h : LimL2Bound l Γ f E) (hB : E < B) :
    ∀ᶠ i in l, L2Bound (Γ i) (f i) B := h B hB

theorem nonneg [l.NeBot] (h : LimL2Bound l Γ f E) : 0 ≤ E := by
  by_contra! he
  obtain ⟨c, hc, hc'⟩ := exists_between he
  obtain ⟨_, hi⟩ := (h c hc).exists
  exact hc'.not_ge hi.nonneg

theorem mono (h : LimL2Bound l Γ f E) (he : E ≤ B) : LimL2Bound l Γ f B :=
  fun _ hB => h _ (he.trans_lt hB)

theorem congr (h : LimL2Bound l Γ f E) (he : ∀ᶠ i in l, f i =ᵐ[Γ i] g i) :
    LimL2Bound l Γ g E :=
  fun _ hB => ((h _ hB).and he).mono fun _ hi => hi.1.congr hi.2

theorem zero (l : Filter ι) (Γ : ∀ i, Measure (Ω i)) :
    LimL2Bound l Γ (fun _ _ => 0) 0 :=
  of_eventually (Eventually.of_forall fun _ => L2Bound.zero _)

theorem add (h : LimL2Bound l Γ f E) (h' : LimL2Bound l Γ g B) :
    LimL2Bound l Γ (fun i x => f i x + g i x) (E + B) := by
  intro C hC
  obtain ⟨ε, hε, hε'⟩ := exists_between (show 0 < (C - (E + B)) / 2 by linarith)
  filter_upwards [h (E + ε) (by linarith), h' (B + ε) (by linarith)] with i hi hj
  exact (hi.add hj).mono (by linarith)

theorem sub (h : LimL2Bound l Γ f E) (h' : LimL2Bound l Γ g B) :
    LimL2Bound l Γ (fun i x => f i x - g i x) (E + B) := by
  intro C hC
  obtain ⟨ε, hε, hε'⟩ := exists_between (show 0 < (C - (E + B)) / 2 by linarith)
  filter_upwards [h (E + ε) (by linarith), h' (B + ε) (by linarith)] with i hi hj
  exact (hi.sub hj).mono (by linarith)

theorem sum {κ : Type*} (s : Finset κ) {X : κ → ∀ i, Ω i → ℝ} {e : κ → ℝ}
    (h : ∀ j ∈ s, LimL2Bound l Γ (X j) (e j)) :
    LimL2Bound l Γ (fun i x => ∑ j ∈ s, X j i x) (∑ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero l Γ
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- The number of steps need only be fixed during the microscopic limit. -/
theorem chain (X : ℕ → ∀ i, Ω i → ℝ) (e : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, LimL2Bound l Γ (fun i x => X (j + 1) i x - X j i x) (e j)) :
    LimL2Bound l Γ (fun i x => X n i x - X 0 i x) (∑ j ∈ Finset.range n, e j) := by
  have hh := sum (Γ := Γ) (X := fun j i x => X (j + 1) i x - X j i x) (e := e)
    (Finset.range n) (fun j hj => h j (Finset.mem_range.mp hj))
  exact hh.congr (Eventually.of_forall fun i => Eventually.of_forall fun x =>
    Finset.sum_range_sub (fun j => X j i x) n)

variable {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)] {Γ' : ∀ i, Measure (Ω' i)}

/-- Transfer an upper limit through a continuous error estimate, including
the case where the limiting error is zero. -/
theorem transform (h : LimL2Bound l Γ f E) {g' : ∀ i, Ω' i → ℝ} {φ : ℝ → ℝ}
    (hc : ContinuousAt φ E)
    (ht : ∀ᶠ i in l, ∀ d > E, L2Bound (Γ i) (f i) d → L2Bound (Γ' i) (g' i) (φ d)) :
    LimL2Bound l Γ' g' (φ E) := by
  intro c hC
  have he : ∀ᶠ d in 𝓝[>] E, φ d < c :=
    (hc.continuousWithinAt).eventually (gt_mem_nhds hC)
  obtain ⟨d, hd, hd'⟩ := (eventually_mem_nhdsWithin.and he).exists
  filter_upwards [ht, h d hd] with i hi hj
  exact (hi d hd hj).mono hd'.le

theorem comp (h : LimL2Bound l Γ f E) {T : ∀ i, Ω' i → Ω i}
    (ht : ∀ᶠ i in l, MeasurePreserving (T i) (Γ' i) (Γ i)) :
    LimL2Bound l Γ' (fun i => f i ∘ T i) E :=
  fun _ hB => ((h _ hB).and ht).mono fun _ hi => hi.1.comp hi.2

end LimL2Bound
end UniqueCFT.Observation
end
