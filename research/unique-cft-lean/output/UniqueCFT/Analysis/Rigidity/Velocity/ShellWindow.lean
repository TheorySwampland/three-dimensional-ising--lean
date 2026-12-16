module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Restrict each scalar coordinate one at a time. This applies
to normalized angular coordinates as well as the log radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Set Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {η ε A : ℝ} {S : Set E}

private theorem zero_link {x u : E} (hu : Near F ε x u)
    (he : ε ≤ 1) (hη : 0 ≤ η) : Good η 0 x 0 u := by
  unfold Good
  rw [sub_zero,sub_zero]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : -η ≤ 1-ε) (sq_nonneg _))
    hu.rate

theorem Local.add_zero (h : Local F ε η (S \ {0})) (he : ε ≤ 1) (hη : 0 ≤ η) :
    Local F ε η S := by
  classical
  intro n p hp
  obtain ⟨U,hu,hg⟩ := h.path n p
  let V (i : ℕ) := if p i = 0 then 0 else U i
  have hv (i : ℕ) (hi : i ≤ n) : Near F ε (p i) (V i) := by
    unfold V
    split_ifs with hx
    · simp [Near,hx]
    exact hu i hi ⟨hp i hi,hx⟩
  refine ⟨V,fun i hi _ => hv i hi,?_⟩
  intro i hi _ _
  by_cases hx : p i = 0
  · have hz : V i = 0 := by simp [V,hx]
    rw [hx,hz]
    exact zero_link (hv _ hi) he hη
  by_cases hy : p (i+1) = 0
  · have hz : V (i+1) = 0 := by simp [V,hy]
    rw [hy,hz]
    exact (zero_link (hv i hi.le) he hη).symm
  simpa only [V,ite_eq_right hx,ite_eq_right hy] using
    hg i hi ⟨hp i hi.le,hx⟩ ⟨hp _ hi,hy⟩

def Narrow (w : ι → E → ℝ) (s : Finset ι) (T : Set E) : Prop :=
  ∀ i ∈ s, ∀ x ∈ T, ∀ y ∈ T, |w i x-w i y| ≤ 2

theorem local_windows (he : 0 ≤ ε) (hη : 0 ≤ η) (hA : 0 ≤ A)
    (w : ι → E → ℝ) (s : Finset ι)
    (hw : ∀ i ∈ s, ∀ x ∈ S, ∀ y ∈ S, min 1 |w i y-w i x| * (‖x‖+‖y‖) ≤ A*‖y-x‖)
    (hp : ∀ T ⊆ S, Narrow w s T → Local F ε η T) :
    Local F ε (η+ε*A*s.card) S := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.card_empty,Nat.cast_zero,mul_zero,add_zero]
    exact hp S Subset.rfl (by simp [Narrow])
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,mul_add,mul_one,← add_assoc]
    refine local_glue (by positivity) he (w i) (hw i (Finset.mem_insert_self _ _)) ?_
    intro j
    refine ih (fun k hk x hx y hy => hw k (Finset.mem_insert_of_mem hk) x hx.1 y hy.1) ?_
    intro T ht hn
    refine hp T (fun x hx => (ht hx).1) ?_
    intro k hk x hx y hy
    rcases Finset.mem_insert.mp hk with rfl|hk
    · have hx' : |w k x-j| ≤ 1 := (ht hx).2
      have hy' : |w k y-j| ≤ 1 := (ht hy).2
      rw [abs_le] at hx' hy' ⊢
      constructor <;> linarith
    exact hn k hk x hx y hy

end UniqueCFT.Rigidity.Velocity.Shell
end
