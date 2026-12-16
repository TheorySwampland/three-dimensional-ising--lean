module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Order.Filter.AtTopBot.Monoid
import Mathlib.Tactic.Linarith

/-! Countably many choices of further lattice subsequences can be
realized on one sequence. Only eventual agreement with a further
cofinal reindexing is needed for convergence in measure. -/

@[expose] public section
namespace UniqueCFT.StripWindow

open Filter

/-- One extraction for every fixed member of a countable collection. -/
theorem simultaneous (P : ℕ → (ℕ → ℕ) → Prop)
    (h : ∀ j (k : ℕ → ℕ), StrictMono k → ∃ l : ℕ → ℕ, StrictMono l ∧ P j (k ∘ l)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ j, ∃ k l : ℕ → ℕ,
      P j k ∧ Tendsto l atTop atTop ∧ k ∘ l =ᶠ[atTop] d := by
  let M := {k : ℕ → ℕ // StrictMono k}
  choose φ hm hp using fun j (k : M) => h j k.val k.property
  let next (j : ℕ) (k : M) : M := ⟨k.val ∘ φ j k, k.property.comp (hm j k)⟩
  let chain : ℕ → M := Nat.rec (motive := fun _ => M) ⟨id, strictMono_id⟩ next
  have he (j n) : (chain (j + 1)).val n = (chain j).val (φ j (chain j) n) := rfl
  let d := fun n => (chain n).val n
  have hd : StrictMono d := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (chain n).property ((Nat.lt_succ_self n).trans_le
      ((hm n (chain n)).id_le (n + 1)))
  have hr (i j : ℕ) (hij : i ≤ j) (n : ℕ) :
      ∃ m, n ≤ m ∧ (chain i).val m = (chain j).val n := by
    induction j, hij using Nat.le_induction generalizing n with
    | base => exact ⟨n, le_rfl, rfl⟩
    | succ j _ ih =>
      obtain ⟨m, hm', he'⟩ := ih (φ j (chain j) n)
      exact ⟨m, ((hm j (chain j)).id_le _).trans hm', he'.trans (he j n).symm⟩
  refine ⟨d, hd, fun j => ?_⟩
  have hl (n) : ∃ m, n ≤ m ∧ (j + 1 ≤ n → (chain (j + 1)).val m = d n) := by
    by_cases hn : j + 1 ≤ n
    · obtain ⟨m, hnm, he'⟩ := hr _ _ hn n
      exact ⟨m, hnm, fun _ => he'⟩
    · exact ⟨n, le_rfl, fun h => (hn h).elim⟩
  choose l hle hall using hl
  refine ⟨(chain (j + 1)).val, l, hp j (chain j), ?_, ?_⟩
  · exact tendsto_atTop_mono hle tendsto_id
  exact (eventually_ge_atTop (j + 1)).mono fun n hn => hall n hn

end UniqueCFT.StripWindow
