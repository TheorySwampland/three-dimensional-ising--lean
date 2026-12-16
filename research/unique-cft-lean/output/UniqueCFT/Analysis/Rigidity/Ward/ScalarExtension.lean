module

public import UniqueCFT.Analysis.Rigidity.Ward.ScalarSlot
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Extension of the separated Ward equation along an algebra map.
Only continuity of the scalar operation on the finite-dimensional
target is needed. The equation on the original slots propagates to
all insertions by algebraic generation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config place separation)
open Function (update)
open Filter TensorProduct
open scoped Topology TensorProduct

theorem tensor_span {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B]
    (π : A →ₐ[ℝ] B) (H : Type*) [AddCommGroup H] [Module ℝ H] :
    Submodule.span B (Set.range (π.toLinearMap.rTensor H)) = ⊤ := by
  let S := Submodule.span B (Set.range (π.toLinearMap.rTensor H))
  apply top_unique
  intro x hx
  clear hx
  change x ∈ S
  induction x using TensorProduct.inductionOn with
  | tmul b y =>
    have h : π.toLinearMap.rTensor H (1 ⊗ₜ[ℝ] y) ∈ S :=
      Submodule.subset_span (Set.mem_range_self _)
    simpa only [LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one,
      smul_tmul',smul_eq_mul,mul_one] using S.smul_mem b h
  | add x y hx hy => exact S.add_mem hx hy

variable {ι E F V W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {D : E →L[ℝ] E} {D' : F →L[ℝ] F}
    {K : Kernel ι E V} {K' : Kernel ι F W} {x : Config ι}

theorem drive_on_image (p : E → F) (π : V →L[ℝ] W)
    (hD : ∀ y, p (D y) = D' (p y)) (hK : ∀ v, K' x (p ∘ v) = π (K x v))
    (Y : Velocity) (v : ι → E) :
    drive Y D' K' x (p ∘ v) = π (drive Y D K x v) := by
  have hs (i : ι) : slot D' (p ∘ v) i = p ∘ slot D v i := by
    rw [slot,slot,Function.comp_update,hD]
    rfl
  simp only [drive,hs,hK,map_sum,map_smul,map_sub]

variable {B : Type*} [CommRing B] [Module B F] [Module B W] [SMulCommClass ℝ B W]
    [FiniteDimensional ℝ W] [Nontrivial ι]

theorem WardLaw.extend (h : WardLaw D K) (p : E → F) (π : V →L[ℝ] W)
    (hspan : Submodule.span B (Set.range p) = ⊤)
    (hD : ∀ y, p (D y) = D' (p y)) (hscale : ∀ c : B, ∀ y, D' (c • y) = c • D' y)
    (hK : ∀ x ∈ (separation ι).region, ∀ v, K' x (p ∘ v) = π (K x v))
    (hS : ∀ x ∈ (separation ι).region, Slots K' x)
    (hB : ∀ x ∈ (separation ι).region, ∀ v i (c : B) y,
      K' x (update v i (c • y)) = c • K' x (update v i y)) :
    WardLaw D' K' := by
  intro x hx Y
  have ht : Tendsto (fun t : ℝ => x+t • Y.motion x) (𝓝 0) (𝓝 x) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  have hu := ht.eventually ((separation ι).region_open.mem_nhds hx)
  refine slots_span p hspan (fun v => HasDerivAt
    (fun t : ℝ => K' (x+t • Y.motion x) v) (drive Y D' K' x v) 0) ?_ ?_ ?_
  · intro v
    rw [drive_on_image p π hD (hK x hx)]
    exact (π.hasFDerivAt.comp_hasDerivAt 0 (h x hx Y v)).congr_of_eventuallyEq
      (hu.mono fun _ h' => hK _ h' v)
  · intro v i y z hy hz
    rw [(hS x hx).drive_add]
    exact (hy.add hz).congr_of_eventuallyEq (hu.mono fun _ h' => (hS _ h').add v i y z)
  intro v i c y hy
  let T : W →ₗ[ℝ] W :=
    { toFun := fun w => c • w
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun a w => (smul_comm a c w).symm }
  rw [drive_smul hscale (hB x hx)]
  exact (T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hy).congr_of_eventuallyEq
    (hu.mono fun _ h' => hB _ h' v i c y)

end UniqueCFT.Rigidity.Ward
end
