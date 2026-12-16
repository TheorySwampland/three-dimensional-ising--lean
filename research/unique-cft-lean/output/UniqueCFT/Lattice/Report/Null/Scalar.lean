module

public import UniqueCFT.Lattice.Report.Null.Mark
public import UniqueCFT.Lattice.Report.Null.Coordinate

/-! Scalar extension preserves the two reduced-inverse identities and
the prescribed mode. Only the new reverse map and the embedding of
invisible readings need to be supplied over the coefficient algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct

variable {A E N H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup H] [Module ℝ H]

private theorem pure_range {i : N →ₗ[ℝ] E} {x : E} (a : A) (h : x ∈ LinearMap.range i) :
    a ⊗ₜ[ℝ] x ∈ LinearMap.range (i.baseChange A) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨a ⊗ₜ[ℝ] n,rfl⟩

def Mode.scalar (D : Mode ℝ E N H) (A : Type) [CommRing A] [Algebra ℝ A] :
    Mode A (A ⊗[ℝ] E) (A ⊗[ℝ] N) (A ⊗[ℝ] H) where
  value := algebraMap ℝ A D.value
  r := D.r.baseChange A
  m := D.m.baseChange A
  U := D.U.baseChange A
  G := D.G.baseChange A
  incl := D.incl.baseChange A
  proj := D.proj.baseChange A
  retract x := by
    induction x using TensorProduct.inductionOn with
    | tmul a n => simp only [LinearMap.baseChange_tmul,D.retract]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  kill x := by
    induction x using TensorProduct.inductionOn with
    | tmul a n => simp only [LinearMap.baseChange_tmul,D.kill,tmul_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  preserve x := by
    induction x using TensorProduct.inductionOn with
    | tmul a n => exact pure_range a (D.preserve n)
    | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  eigen x := by
    induction x using TensorProduct.inductionOn with
    | tmul a n => simp only [LinearMap.baseChange_tmul,D.eigen,algebraMap_smul,tmul_smul]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,smul_add]
  section_eq x := by
    induction x using TensorProduct.inductionOn with
    | tmul a n => simp only [LinearMap.baseChange_tmul,D.section_eq]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  reduced x := by
    induction x using TensorProduct.inductionOn with
    | tmul a n => simp only [LinearMap.baseChange_tmul,D.reduced,tmul_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  mark y := by
    induction y using TensorProduct.inductionOn with
    | tmul a y =>
      simpa only [LinearMap.baseChange_tmul,tmul_sub,algebraMap_smul,tmul_smul] using
        pure_range a (D.mark y)
    | add x y hx hy =>
      simp only [map_add,smul_add,add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
  left x := by
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      rw [map_sub,map_smul]
      simpa only [map_sub,map_smul,LinearMap.baseChange_tmul,tmul_sub,algebraMap_smul,tmul_smul]
        using pure_range a (D.left x)
    | add x y hx hy =>
      simp only [map_add,smul_add,add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
  right x := by
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      simpa only [LinearMap.baseChange_tmul,tmul_sub,algebraMap_smul,tmul_smul] using
        pure_range a (D.right x)
    | add x y hx hy =>
      simp only [map_add,smul_add,add_sub_add_comm]
      exact Submodule.add_mem _ hx hy

variable {B : Base A} (D : Mode ℝ E N H)
  (R : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] E) (σ : A ⊗[ℝ] N →ₗ[A] A ⊗[ℝ] E)

def Mode.system (hR : B.Small 1 (R - D.r.baseChange A))
    (hσ : B.Small 1 (σ - D.incl.baseChange A))
    (hi : ∀ n, R (σ n) ∈ LinearMap.range σ) : System B (D.scalar A) :=
  ⟨R,σ,hR,hσ,hi⟩

theorem Mode.exists_marker (hR : B.Small 1 (R - D.r.baseChange A))
    (hσ : B.Small 1 (σ - D.incl.baseChange A))
    (hi : ∀ n, R (σ n) ∈ LinearMap.range σ) :
    Nonempty (Marker (D.system R σ hR hσ hi)) :=
  (D.system R σ hR hσ hi).marker

end UniqueCFT.Report.Null
end
