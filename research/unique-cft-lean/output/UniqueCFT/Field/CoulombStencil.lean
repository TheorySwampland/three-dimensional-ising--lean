module

public import UniqueCFT.Analysis.SecondDifferenceBasic
public import QFTInfra.Foundation.TestFunction
import Mathlib.Data.Fintype.EquivFin

/-! Centered Laplacian stencils against a positive kernel.
A finite linear combination on a half-space can probe both variables of
the kernel at once. No point of the stencil lies on the reflection plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter QFTInfra.Foundation
open scoped Topology

/-- Every small centered Laplacian difference on an open set is a linear
combination of evaluations there, with coefficients independent of the test. -/
theorem eventually_diffLaplacian_stencil {x : Point 2} {U : Set (Point 2)}
    (hu : U ∈ 𝓝 x) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ (n : ℕ) (u : Fin n → Point 2) (w : Fin n → ℝ),
      (∀ i, u i ∈ U) ∧ ∀ f : Point 2 → ℝ, diffLaplacian h f x = ∑ i, w i * f (u i) := by
  let e : Fin 3 → Point 2 := fun i => Pi.single i 1
  let z (h : ℝ) (i : Fin 3 × Fin 3) : Point 2 :=
    ![x + h • e i.1, x, x - h • e i.1] i.2
  have hz : ∀ᶠ h : ℝ in 𝓝 0, ∀ i, z h i ∈ U := by
    refine eventually_all.mpr ?_
    rintro ⟨i, j⟩
    have hc : ContinuousAt (fun h => z h (i,j)) 0 := by
      fin_cases j <;> simp [z] <;> fun_prop
    apply hc.eventually
    fin_cases j <;> simpa [z] using (show ∀ᶠ y in 𝓝 x, y ∈ U from hu)
  filter_upwards [hz] with h hh
  let c (i : Fin 3 × Fin 3) : ℝ := ![1,-2,1] i.2 / h ^ 2
  let b := Fintype.equivFin (Fin 3 × Fin 3)
  refine ⟨_, z h ∘ b.symm, c ∘ b.symm, fun i => hh _, fun f => ?_⟩
  rw [← Equiv.sum_comp b]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type, diffLaplacian]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_three, c, z, e]
  ring

/-- Transfer an evaluation Cauchy bound to a signed Laplacian stencil. -/
theorem eventually_diffLaplacian_sq_le {x : Point 2} {U : Set (Point 2)}
    {g : Point 2 → ℝ} {H : Point 2 → Point 2 → ℝ} {C : ℝ}
    (hu : U ∈ 𝓝 x)
    (hb : ∀ (n : ℕ) (u : Fin n → Point 2) (w : Fin n → ℝ), (∀ i, u i ∈ U) →
      (∑ i, w i * g (u i)) ^ 2 ≤ (∑ i, ∑ j, w i * w j * H (u i) (u j)) * C) :
    ∀ᶠ h : ℝ in 𝓝 0, diffLaplacian h g x ^ 2 ≤
      diffLaplacian h (fun v => diffLaplacian h (H v) x) x * C := by
  filter_upwards [eventually_diffLaplacian_stencil hu] with h hh
  obtain ⟨n, u, w, hU, he⟩ := hh
  rw [he, he]
  simp only [he, Finset.mul_sum, ← mul_assoc]
  exact hb n u w hU

end UniqueCFT
end
