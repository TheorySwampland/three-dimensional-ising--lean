module

public import UniqueCFT.Analysis.Quadrature.Line
public import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Regular cubic grids with arbitrary offsets. The period and derivative
bounds are imposed on coordinate lines, with no mixed derivatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open Function

abbrev Point := Fin 3 → ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {M : ℝ} {N : ℕ}

def AlongAxes (f : Point → E) (M : ℝ) : Prop :=
  ∀ (x : Point) (i : Fin 3), Line (fun t => f (update x i t)) M

def node (a : Fin 3 → Fin N) : Point := fun i => ((a i).val:ℝ)/N

def grid (N : ℕ) (f : Point → E) (x : Point) : E :=
  avg fun a : Fin 3 → Fin N => f (x + node a)

private theorem sum_axis (i : Fin 3) (f : Point → E) (x : Point) :
    grid N f x =
      avg (fun a : {j // j ≠ i} → Fin N =>
        avg fun b : Fin N => f (x + node ((Equiv.funSplitAt i _).symm (b,a)))) := by
  let e := Equiv.funSplitAt i (Fin N)
  rw [grid,← avg_equiv e.symm,avg_prod,avg_comm]

theorem AlongAxes.axis (hf : AlongAxes f M) (hN : 0 < N) (i : Fin 3) (x y : Point)
    (he : ∀ j, j ≠ i → x j = y j) :
    ‖grid N f x - grid N f y‖ ≤ M/(N:ℝ)^4 := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  rw [sum_axis i,sum_axis i]
  apply norm_avg_sub_le
  intro a
  let z : Point := fun j => if h : j = i then 0 else x j + ((a ⟨j,h⟩).val:ℝ)/N
  have ha (v : Point) (hv : ∀ j, j ≠ i → x j = v j) (b : Fin N) :
      v + node ((Equiv.funSplitAt i _).symm (b,a)) = update z i (v i + (b.val:ℝ)/N) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [node,Equiv.funSplitAt,Equiv.piSplitAt]
    · simp [node,Equiv.funSplitAt,Equiv.piSplitAt,hj,z,hv j hj]
  have hx := ha x (fun _ _ => rfl)
  have hy := ha y he
  simp only [hx,hy]
  exact (hf z i).sample_diff hN (x i) (y i)

theorem AlongAxes.grid_diff (hf : AlongAxes f M) (hN : 0 < N) (x y : Point) :
    ‖grid N f x - grid N f y‖ ≤ 3*M/(N:ℝ)^4 := by
  let a := update x (0 : Fin 3) (y 0)
  let b := update a (1 : Fin 3) (y 1)
  have h₁ := hf.axis hN 0 x a fun j hj => by unfold a; rw [update_of_ne hj]
  have h₂ := hf.axis hN 1 a b fun j hj => by unfold b; rw [update_of_ne hj]
  have h₃ := hf.axis hN 2 b y fun j hj => by
    fin_cases j
    · simp [a,b]
    · simp [b]
    · exact (hj rfl).elim
  exact (norm_sub_le_norm_sub_add_norm_sub _ (grid N f a) _).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (grid N f b) _).trans
      (add_le_add h₂ h₃))).trans_eq (by ring))

end UniqueCFT.Rigidity.Quadrature
end
