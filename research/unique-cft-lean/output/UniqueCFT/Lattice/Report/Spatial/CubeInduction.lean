module

public import UniqueCFT.Lattice.Report.Spatial.CubeAxes
import Mathlib.GroupTheory.Perm.Sign

/-! The coordinate mirrors and transpositions generate the entire
group of signed cubic permutations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Cube

theorem induction {P : Cube → Prop} (h1 : P 1) (hA : ∀ i, P (axisReflection i))
    (hE : ∀ i j, i ≠ j → P (exchange i j)) (hm : ∀ g k, P g → P k → P (g*k)) :
    ∀ g, P g := by
  let perm := fun p : Equiv.Perm (Fin 3) => (⟨p,fun _ => false⟩ : Cube)
  have hp (p : Equiv.Perm (Fin 3)) : P (perm p) := by
    induction p using Equiv.Perm.swap_induction_on with
    | one => exact h1
    | swap_mul p i j hij ih => exact hm (perm p) _ ih (hE i j hij)
  let flip := fun s : Finset (Fin 3) => (⟨Equiv.refl _,fun i => decide (i ∈ s)⟩ : Cube)
  have hf (s : Finset (Fin 3)) : P (flip s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : flip ∅ = 1 := by
        refine Cube.ext rfl ?_
        funext i
        change decide (i ∈ (∅ : Finset (Fin 3))) = false
        simp
      rwa [he]
    | @insert i s hi ih =>
      have he : flip (insert i s) = axisReflection i * flip s := by
        refine Cube.ext rfl ?_
        funext j
        change decide (j ∈ insert i s) = xor (decide (j = i)) (decide (j ∈ s))
        by_cases h : j = i
        · simp [h,hi]
        simp [h]
      rw [he]
      exact hm _ _ (hA i) ih
  intro g
  let s := Finset.univ.filter fun i => g.reverse i = true
  have he : g = flip s * perm g.axis := by
    refine Cube.ext rfl ?_
    funext i
    change g.reverse i = xor (decide (i ∈ s)) false
    simp [s]
  exact Eq.mpr (congrArg P he) (hm _ _ (hf s) (hp g.axis))

end UniqueCFT.Report.Spatial.Cube
end
