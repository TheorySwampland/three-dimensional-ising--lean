module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellPath
import Mathlib.Tactic.Linarith

/-! Components in a shell can be treated independently. The only
paths that must be tested are those staying in one shell throughout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {η ε A : ℝ} {S : Set E} {n j : ℕ} {p : ℕ → E}

theorem split (hj : p j ∉ S)
    (hl : Path F ε η S (j-1) p)
    (hr : Path F ε η S (n-(j+1)) (fun i => p (j+1+i))) :
    Path F ε η S n p := by
  obtain ⟨U,hu,hg⟩ := hl
  obtain ⟨V,hv,hf⟩ := hr
  refine ⟨fun i => if i < j then U i else V (i-(j+1)),?_,?_⟩
  · intro i hi hx
    have hne : i ≠ j := by rintro rfl; contradiction
    dsimp only at hv ⊢
    split_ifs with hit
    · exact hu i (by omega) hx
    have he : j+1+(i-(j+1)) = i := by omega
    have hh := hv (i-(j+1)) (by omega)
    rw [he] at hh
    exact hh hx
  intro i hi hx hy
  have hne : i ≠ j := by rintro rfl; contradiction
  have hne' : i+1 ≠ j := by rintro rfl; contradiction
  dsimp only at hf ⊢
  by_cases hit : i < j
  · rw [ite_eq_left hit,ite_eq_left (by omega : i+1 < j)]
    exact hg i (by omega) hx hy
  rw [ite_eq_right hit,ite_eq_right (by omega : ¬i+1 < j)]
  have he : j+1+(i-(j+1)) = i := by omega
  have he' : j+1+(i-(j+1)+1) = i+1 := by omega
  have hh := hf (i-(j+1)) (by omega)
  rw [he,he'] at hh
  rw [show i+1-(j+1) = i-(j+1)+1 by omega]
  exact hh hx hy

def Local (F : E → ℝ) (ε η : ℝ) (S : Set E) : Prop :=
  ∀ n p, (∀ i ≤ n, p i ∈ S) → Path F ε η S n p

theorem Local.path (h : Local F ε η S) (n : ℕ) (p : ℕ → E) :
    Path F ε η S n p := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hs : ∀ i ≤ n, p i ∈ S
    · exact h _ _ hs
    push Not at hs
    obtain ⟨j,hj,hx⟩ := hs
    by_cases hn : n = 0
    · subst n
      refine ⟨0,?_,fun i hi => by omega⟩
      intro i hi hz
      exact (hx (by rwa [show j=i by omega])).elim
    exact split hx (ih (j-1) (by omega) p) (ih (n-(j+1)) (by omega) _)

theorem Local.mono {T : Set E} (h : Local F ε η S) (ht : T ⊆ S) :
    Local F ε η T := fun n p _ => (h.path n p).mono ht

theorem local_glue (h : 0 ≤ η) (he : 0 ≤ ε) (w : E → ℝ)
    (hw : ∀ x ∈ S, ∀ y ∈ S, min 1 |w y-w x| * (‖x‖+‖y‖) ≤ A*‖y-x‖)
    (hp : ∀ j : ℤ, Local F ε η (S ∩ {x | |w x-j| ≤ 1})) :
    Local F ε (η+ε*A) S :=
  fun n p _ => glue h he w hw (fun j => (hp j).path n p)

theorem local_mild (he : 0 ≤ ε) (hη : 0 ≤ η) (hm : η+3*ε ≤ 1/4)
    (h : ∀ t : ℝ, Local F ε η (S ∩ zone t)) :
    Chain.MildSpeed S F (1+ε) :=
  mild he hη hm (fun n p _ t => (h t).path n p)

theorem failure (he : 0 ≤ ε) (hη : 0 ≤ η) (hm : η+3*ε ≤ 1/4)
    (h : ¬Chain.MildSpeed S F (1+ε)) :
    ∃ (t : ℝ) (n : ℕ) (p : ℕ → E),
      (∀ i ≤ n, p i ∈ S ∩ zone t) ∧ ¬Path F ε η (S ∩ zone t) n p := by
  contrapose! h
  exact local_mild he hη hm h

end UniqueCFT.Rigidity.Velocity.Shell
end
