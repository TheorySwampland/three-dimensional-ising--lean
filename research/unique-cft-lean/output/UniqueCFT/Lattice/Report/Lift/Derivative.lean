module

public import UniqueCFT.Lattice.Report.Lift.Response
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiate the finite block before taking any scaling limit.
Every fine letter contributes once with the unperturbed probabilities
at all other sites. The gain contributes a separate term. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} (K : Kernel P.menu.A) (L : Direction P i)
    (n : ℕ) (hn : 0 < n) (Δ α β : ℝ) (b : P.menu.A) (X : TemperedField)

instance : Zero (Direction P i) where
  zero := {
    val := fun _ _ => 0
    localAt := fun _ => measurable_const
    bounded := ⟨0,fun _ _ => (abs_zero).le⟩
    zero := fun _ => Finset.sum_const_zero
    flip := fun _ _ => rfl }

@[simp] theorem Direction.zero_val (b : P.menu.A) (X : TemperedField) :
    (0 : Direction P i).val b X = 0 := rfl

def fineShift (j : Index n) (X : TemperedField) :=
  Coupling.shift (latticePoint 1 j.val) (fine n hn Δ X)

theorem block_differentiable (x : Table n P.menu.A) :
    DifferentiableAt ℝ (fun t => ((P.menu.rule i).block n t P.menu.mark x).mass b) α := by
  let F := P.menu.rule i
  let y := fun l => U n (F.test l) P.menu.mark x
  have ha := (analyticAt_id (𝕜 := ℝ) (z := α)).smul (analyticAt_const (v := y))
  exact (((F.regular b).2 _).fun_comp ha).differentiableAt

private theorem row_product {I : Type} [Fintype I] [DecidableEq I] (f g : I → ℝ) :
    HasDerivAt (fun z : ℝ => ∏ j, (f j + z*g j))
      (∑ j, g j * ∏ k ∈ Finset.univ.erase j, f k) 0 := by
  have h (j : I) : HasDerivAt (fun z : ℝ => f j + z*g j) (g j) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (g j)).const_add (f j))
  have hh := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun j _ => h j)
  simpa only [zero_mul,add_zero,smul_eq_mul,mul_comm (g _)] using hh

private theorem gain_change (x : Table n P.menu.A) :
    HasDerivAt (fun z => ((P.menu.rule i).block n (α+z*β) P.menu.mark x).mass b)
      (deriv (fun t => ((P.menu.rule i).block n t P.menu.mark x).mass b) α * β) 0 := by
  have hh : HasDerivAt (fun z : ℝ => α+z*β) β 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const β).const_add α)
  have hd := (block_differentiable (i := i) n (α+0*β) b x).hasDerivAt.comp 0 hh
  simpa only [zero_mul,add_zero,Function.comp_def] using hd

theorem response_eq :
    response K L n hn Δ α β b X =
      ∑ x : Table n P.menu.A,
        ((∑ j : Index n, L.val (x j) (fineShift n hn Δ j X) *
          ∏ k ∈ Finset.univ.erase j, (K (fineShift n hn Δ k X)).mass (x k)) *
          ((P.menu.rule i).block n α P.menu.mark x).mass b +
        (∏ k : Index n, (K (fineShift n hn Δ k X)).mass (x k)) *
          (deriv (fun t => ((P.menu.rule i).block n t P.menu.mark x).mass b) α * β)) := by
  apply HasDerivAt.deriv
  unfold variation
  apply HasDerivAt.fun_sum
  intro x _
  have h := (row_product (fun j => (K (fineShift n hn Δ j X)).mass (x j))
    (fun j => L.val (x j) (fineShift n hn Δ j X))).fun_mul (gain_change (i := i) n α β b x)
  simpa only [zero_mul,add_zero,fineShift] using h

theorem variation_deriv :
    HasDerivAt (variation K L n hn Δ α β b X) (response K L n hn Δ α β b X) 0 := by
  rw [response_eq]
  unfold variation
  apply HasDerivAt.fun_sum
  intro x _
  have h := (row_product (fun j => (K (fineShift n hn Δ j X)).mass (x j))
    (fun j => L.val (x j) (fineShift n hn Δ j X))).fun_mul (gain_change (i := i) n α β b x)
  simpa only [zero_mul,add_zero,fineShift] using h

theorem response_zero :
    response K (0 : Direction P i) n hn Δ α β b X =
      ∑ x : Table n P.menu.A, (∏ k : Index n, (K (fineShift n hn Δ k X)).mass (x k)) *
        (deriv (fun t => ((P.menu.rule i).block n t P.menu.mark x).mass b) α * β) := by
  rw [response_eq]
  simp

end UniqueCFT.Report.Lift
end
