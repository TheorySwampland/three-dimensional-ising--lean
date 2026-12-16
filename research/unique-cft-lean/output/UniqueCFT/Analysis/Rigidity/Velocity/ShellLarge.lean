module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellLocal
public import UniqueCFT.Analysis.Rigidity.Velocity.ShellSample
import Mathlib.Tactic.Linarith

/-! Any surviving path obstruction can be confined to a single
bounded-ratio shell and must visit arbitrarily many distinct points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {η ε : ℝ}

theorem sparse (m : ℕ) (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) (he : 0 < ε) (hη : 0 ≤ η) :
    ∃ r > (0:ℝ), ∀ {S : Set E}, S ⊆ closedBall 0 r →
      ∀ (t : ℝ) (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S ∩ zone t) →
      ∀ q : Fin m → E, (∀ i ≤ n, p i ∈ Set.range q) →
        Path F ε η (S ∩ zone t) n p := by
  classical
  obtain ⟨r,hr,hs⟩ := sample (Option (Fin m)) hF hz hn he
  refine ⟨r,hr,?_⟩
  intro S hS t n p hp q hq
  let Q : Option (Fin m) → E := fun j =>
    j.elim 0 (fun k => if q k ∈ S ∩ zone t then q k else 0)
  have hQ (j : Option (Fin m)) : Q j ∈ S ∩ zone t ∨ Q j = 0 := by
    cases j with
    | none => exact Or.inr rfl
    | some j =>
      change (if q j ∈ S ∩ zone t then q j else 0) ∈ S ∩ zone t ∨
        (if q j ∈ S ∩ zone t then q j else 0) = 0
      split_ifs with h
      · exact Or.inl h
      exact Or.inr rfl
  obtain ⟨U,hu,hg⟩ := hs t Q
    (fun j => (hQ j).elim (fun h => hS h.1)
      (fun h => h.symm ▸ mem_closedBall_self hr.le))
    (fun j => (hQ j).imp_left And.right)
  have hG (i : ℕ) : ∃ j, i ≤ n → Q j = p i := by
    by_cases hi : i ≤ n
    · obtain ⟨k,hk⟩ := hq i hi
      exact ⟨some k,fun _ => by simp [Q,hk,(hp i hi).1,(hp i hi).2]⟩
    exact ⟨none,fun h => (hi h).elim⟩
  choose g hg' using hG
  refine ⟨fun i => U (g i),?_,?_⟩
  · intro i hi _
    rw [← hg' i hi]
    exact hu _
  intro i hi _ _
  rw [← hg' i hi.le,← hg' (i+1) hi]
  have hm := hg (g i) (g (i+1))
  unfold Good at hm ⊢
  exact le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hη) (sq_nonneg _)) hm

theorem large (m : ℕ) (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) (he : 0 < ε) (hη : 0 ≤ η) (hm : η+3*ε ≤ 1/4) :
    ∃ r > (0:ℝ), ∀ {S : Set E}, S ⊆ closedBall 0 r →
      ¬Chain.MildSpeed S F (1+ε) →
      ∃ (t : ℝ) (n : ℕ) (p : ℕ → E),
        (∀ i ≤ n, p i ∈ S ∩ zone t) ∧ ¬Path F ε η (S ∩ zone t) n p ∧
        ∀ q : Fin m → E, ∃ i ≤ n, p i ∉ Set.range q := by
  obtain ⟨r,hr,hs⟩ := sparse m hF hz hn he hη
  refine ⟨r,hr,?_⟩
  intro S hS hf
  obtain ⟨t,n,p,hp,hnp⟩ := failure he.le hη hm hf
  refine ⟨t,n,p,hp,hnp,?_⟩
  intro q
  by_contra! hq
  exact hnp (hs hS t n p hp q hq)

end UniqueCFT.Rigidity.Velocity.Shell
end
