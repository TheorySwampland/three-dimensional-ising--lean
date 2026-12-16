module

public import UniqueCFT.Analysis.Rigidity.Velocity.StageFiber
import Mathlib.Tactic.Choose

/-! A rule with a fixed number of extensions gives simultaneous
choices on a tree with unrestricted branching. At every split the
two new sites and their velocities are remembered by all descendants. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Route (S : Set E) := ℕ → Bool → S

namespace Branch

variable {S : Set E} {G : Rule.{0} E} {ι τ : Type}

def pair (b : Bool → S) : Bool → E := fun j => (b j).val

def tail (q : Route S) : Route S := fun n => q (n+1)

def Common (q r : Route S) (k : ℕ) : Prop :=
  ∀ j ≤ k, q j = r j

def Fields (S : Set E) (G : Rule.{0} E) (n : ℕ) (U : Route S → E → E) : Prop :=
  ∀ k < n, ∀ q : Route S, ∃ W : Bool → E, ∀ r : Route S, Common q r k →
    ∀ y ∈ S, adjoinPoint W (U r y) ∈ G.configs (adjoinPoint (pair (q k)) y)

private theorem subset {p V : ι → E} {y v : E}
    (h : adjoinPoint V v ∈ G.configs (adjoinPoint p y)) (e : τ → ι) :
    adjoinPoint (V ∘ e) v ∈ G.configs (adjoinPoint (p ∘ e) y) := by
  have he (p : ι → E) (y : E) : adjoinPoint p y ∘ Sum.map e id = adjoinPoint (p ∘ e) y := by
    funext i
    cases i <;> rfl
  simpa only [he] using G.restrict h (Sum.map e (id : Unit → Unit))

private theorem left {p V : ι → E} {q W : Bool → E} {y v : E}
    (h : adjoinPoint (Sum.elim V W) v ∈ G.configs (adjoinPoint (Sum.elim p q) y)) :
    adjoinPoint V v ∈ G.configs (adjoinPoint p y) :=
  subset h Sum.inl

private theorem right {p V : ι → E} {q W : Bool → E} {y v : E}
    (h : adjoinPoint (Sum.elim V W) v ∈ G.configs (adjoinPoint (Sum.elim p q) y)) :
    adjoinPoint W v ∈ G.configs (adjoinPoint q y) :=
  subset h Sum.inr

theorem build {n : ℕ} {p V : ι → E}
    (h : V ∈ stage Bool S G (n+1) p) :
    ∃ U : Route S → E → E, Fields S G n U ∧
      ∀ q y, y ∈ S → adjoinPoint V (U q y) ∈ G.configs (adjoinPoint p y) := by
  induction n generalizing ι with
  | zero =>
    have hh (y : E) : ∃ v, y ∈ S → adjoinPoint V v ∈ G.configs (adjoinPoint p y) := by
      by_cases hy : y ∈ S
      · obtain ⟨v,hv,_⟩ := stageFiber_pair h hy hy
        exact ⟨v,fun _ => hv⟩
      exact ⟨0,fun h' => (hy h').elim⟩
    choose u hu using hh
    exact ⟨fun _ => u,fun _ hk => (Nat.not_lt_zero _ hk).elim,fun _ => hu⟩
  | succ n ih =>
    have hh (b : Bool → S) : ∃ (W : Bool → E) (U : Route S → E → E), Fields S G n U ∧
        ∀ q y, y ∈ S → adjoinPoint (Sum.elim V W) (U q y) ∈
          G.configs (adjoinPoint (Sum.elim p (pair b)) y) := by
      obtain ⟨W,hW⟩ := (stage_iff.mp h).2 (pair b) (fun i => (b i).property)
      exact ⟨W,ih hW⟩
    choose W U hu hv using hh
    refine ⟨fun q => U (q 0) (tail q),?_,fun q y hy => left (hv (q 0) (tail q) y hy)⟩
    intro k hk q
    cases k with
    | zero =>
      refine ⟨W (q 0),fun r hr y hy => ?_⟩
      change adjoinPoint _ (U (r 0) (tail r) y) ∈ _
      rw [← hr 0 le_rfl]
      exact right (hv (q 0) (tail r) y hy)
    | succ k =>
      obtain ⟨T,hT⟩ := hu (q 0) k (Nat.lt_of_succ_lt_succ hk) (tail q)
      refine ⟨T,fun r hr y hy => ?_⟩
      change adjoinPoint _ (U (r 0) (tail r) y) ∈ _
      rw [← hr 0 (Nat.zero_le _)]
      exact hT (tail r) (fun i hi => hr (i+1) (Nat.succ_le_succ hi)) y hy

end Branch
end UniqueCFT.Rigidity.Velocity
end
