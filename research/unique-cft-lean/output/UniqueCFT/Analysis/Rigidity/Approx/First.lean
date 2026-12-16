module

public import Mathlib.Data.Finsupp.Option
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-! Select a unique lowest monomial of an arbitrary nonempty support
using positive integral weights. The weight on the distinguished
variable stays one, so the weights can be realized by a shear. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

variable {σ : Type}

private theorem attain {α : Type} {S : Set α} (h : S.Nonempty) (f : α → ℕ) :
    ∃ d ∈ S, ∀ e ∈ S, f d ≤ f e := by
  classical
  have he : ∃ n : ℕ, ∃ d ∈ S, f d = n := ⟨_,h.choose,h.choose_spec,rfl⟩
  obtain ⟨d,hd,hf⟩ := Nat.find_spec he
  exact ⟨d,hd,fun e he' => hf.le.trans (Nat.find_min' he ⟨e,he',rfl⟩)⟩

def partialWeight (s : Finset σ) (m : σ → ℕ) (d : Option σ →₀ ℕ) :=
  d none + ∑ i ∈ s, (m i+1)*d (some i)

private theorem step_weight (s : Finset σ) (m : σ → ℕ) (i : σ) (hi : i ∉ s)
    (N : ℕ) [DecidableEq σ] (e : Option σ →₀ ℕ) :
    partialWeight (insert i s) (Function.update m i N) e =
      partialWeight s m e + (N+1)*e (some i) := by
  have hu : ∑ j ∈ s, (Function.update m i N j+1)*e (some j) =
      ∑ j ∈ s, (m j+1)*e (some j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
  rw [partialWeight,partialWeight,Finset.sum_insert hi,Function.update_self,hu,
    add_comm ((N+1)*_),add_assoc]

private theorem first_partial (s : Finset σ) {S : Set (Option σ →₀ ℕ)} (hs : S.Nonempty) :
    ∃ m : σ → ℕ, ∃ d ∈ S, ∀ e ∈ S, partialWeight s m e ≤ partialWeight s m d →
      e none = d none ∧ ∀ i ∈ s, e (some i) = d (some i) := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨d,hd,hm⟩ := attain hs (fun x => x none)
    refine ⟨fun _ => 0,d,hd,fun e he h => ⟨?_,by simp⟩⟩
    exact le_antisymm (by simpa [partialWeight] using h) (hm e he)
  | @insert i s hi ih =>
    obtain ⟨b,hb,hm⟩ := attain hs (fun x => x (some i))
    let T := {x ∈ S | x (some i) = b (some i)}
    obtain ⟨m,d,hd,hmin⟩ := ih (show T.Nonempty from ⟨b,hb,rfl⟩)
    let N := partialWeight s m d
    refine ⟨Function.update m i N,d,hd.1,?_⟩
    intro e he h
    rw [step_weight s m i hi,step_weight s m i hi] at h
    have hle : d (some i) ≤ e (some i) := hd.2.le.trans (hm e he)
    have heq : e (some i) = d (some i) := by
      by_contra hn
      have hl := Nat.mul_le_mul_left (N+1) (Nat.succ_le_of_lt (lt_of_le_of_ne hle (Ne.symm hn)))
      rw [Nat.mul_succ] at hl
      change partialWeight s m e + (N+1)*e (some i) ≤ N + (N+1)*d (some i) at h
      omega
    rw [heq] at h
    obtain ⟨h₀,hr⟩ := hmin e ⟨he,heq.trans hd.2⟩ (Nat.le_of_add_le_add_right h)
    refine ⟨h₀,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact heq
    exact hr j hj

theorem first_weight [Fintype σ] {S : Set (Option σ →₀ ℕ)} (hs : S.Nonempty) :
    ∃ m : σ → ℕ, ∃ d ∈ S, ∀ e ∈ S, partialWeight Finset.univ m e ≤
      partialWeight Finset.univ m d → e = d := by
  obtain ⟨m,d,hd,hm⟩ := first_partial Finset.univ hs
  refine ⟨m,d,hd,fun e he h => ?_⟩
  obtain ⟨h₀,hi⟩ := hm e he h
  ext i
  cases i
  · exact h₀
  exact hi _ (Finset.mem_univ _)

end UniqueCFT.Rigidity.Approx
end
