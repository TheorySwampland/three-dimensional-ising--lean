module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! An operator commuting with a family of symmetric maps preserves
the kernel of projection to its common fixed space, also after an
arbitrary extension of real scalars. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open scoped InnerProductSpace TensorProduct

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {ι : Type*}

theorem factor_fixed (S : Submodule ℝ H) (G : ι → Module.End ℝ H)
    (hG : ∀ i x y, ⟪G i x, y⟫_ℝ = ⟪x,G i y⟫_ℝ)
    (hS : ∀ x, x ∈ S ↔ ∀ i, G i x = x)
    {E : Type} [AddCommGroup E] [Module ℝ E] (L : H →ₗ[ℝ] E)
    (hL : ∀ i x, L (G i x) = L x) (x : H) :
    L x = L (S.orthogonalProjectionOnto x) := by
  have hf : (LinearMap.ker L)ᗮ ≤ S := by
    intro y hy
    refine (hS _).mpr fun i => ext_inner_left ℝ fun z => ?_
    have hk : G i z - z ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker,map_sub,hL,sub_self]
    have hu := (Submodule.mem_orthogonal _ _).mp hy _ hk
    rw [inner_sub_left,hG,sub_eq_zero] at hu
    exact hu
  have hk : Sᗮ ≤ LinearMap.ker L :=
    Submodule.orthogonal_le_iff_orthogonal_le.mpr hf
  have he := LinearMap.mem_ker.mp (hk (Submodule.sub_starProjection_mem_orthogonal x))
  rw [map_sub,sub_eq_zero] at he
  exact he

theorem projection_fixed (A : Type) [CommRing A] [Algebra ℝ A]
    (S : Submodule ℝ H) (G : ι → Module.End ℝ H)
    (hG : ∀ i x y, ⟪G i x, y⟫_ℝ = ⟪x,G i y⟫_ℝ)
    (hS : ∀ x, x ∈ S ↔ ∀ i, G i x = x)
    (C : Module.End A (A ⊗[ℝ] H))
    (hC : ∀ i x, C ((G i).baseChange A x) = (G i).baseChange A (C x))
    (y : A ⊗[ℝ] H) :
    let p := S.orthogonalProjectionOnto.toLinearMap.baseChange A
    let j := S.subtype.baseChange A
    p (C y) = p (C (j (p y))) := by
  intro p j
  have hp (i : ι) (x : H) : S.orthogonalProjectionOnto (G i x) =
      S.orthogonalProjectionOnto x := by
    refine ext_inner_left ℝ fun z => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,←hG,(hS _).mp z.property]
  have he (i : ι) (z : A ⊗[ℝ] H) : p ((G i).baseChange A z) = p z := by
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      rw [LinearMap.baseChange_tmul]
      exact congrArg (fun t : S => a ⊗ₜ[ℝ] t) (hp i x)
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    let L : H →ₗ[ℝ] A ⊗[ℝ] ↥S :=
      ((p.comp C).restrictScalars ℝ).comp (TensorProduct.mk ℝ A H a)
    have hl (i : ι) (z : H) : L (G i z) = L z := by
      change p (C (a ⊗ₜ[ℝ] G i z)) = p (C (a ⊗ₜ[ℝ] z))
      rw [←LinearMap.baseChange_tmul,hC,he]
    exact factor_fixed S G hG hS L hl x
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,map_add,map_add]

end UniqueCFT.Report.Null
end
