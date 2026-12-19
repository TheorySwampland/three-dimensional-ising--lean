module

public import StressTensor.IsingIII.EvenPair.Tensor.Total
public import UniqueCFT.Entropy.Kosaki.Tensor

/-! The Hilbert tensor norm is the independent L² norm. The two
sampling inequalities therefore control the image of an entire linear
combination of local products without any dependence on its length. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Tensor

open Filter Set MeasureTheory UniqueCFT UniqueCFT.Coupling UniqueCFT.Radial
open UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {μ : FieldLaw} {U V U' V' : Set (Point 2)} {C D : ℝ}

open scoped TensorProduct

#check @TensorModel.embed
#check @TensorModel.embed_pair
#check @TensorProduct.inner_tmul
#check @TensorProduct.inner_mapIncl_mapIncl
#check @TensorProduct.norm_tmul
#check @TensorProduct.mapL_tmul
#check @TensorProduct.norm_mapL_le
#check @LinearMap.extendOfNorm
#check @LinearMap.extendOfNorm_eq
#check @LinearMap.opNorm_extendOfNorm_le
#check @productVector_inner
#check @productSpace_top

private def independent (μ : FieldLaw) :
    TensorModel (Ambient μ) (Lp ℝ 2 (μ.toMeasure.prod μ.toMeasure)) where
  pair := productVector
  inner_pair a b c d := productVector_inner a c b d
  total := by
    simpa only [productSpace, productSet, Submodule.mem_top, true_and] using
      (productSpace_top (μ := μ.toMeasure) (ν := μ.toMeasure))

private def samples (μ : FieldLaw) (U V : Set (Point 2)) :
    localSpace μ U ⊗[ℝ] localSpace μ V →ₗ[ℝ] Lp ℝ 2 (μ.toMeasure.prod μ.toMeasure) :=
  (independent μ).embed.comp
    (TensorProduct.mapIncl (localSpace μ U) (localSpace μ V))

private theorem samples_inner (x y : localSpace μ U ⊗[ℝ] localSpace μ V) :
    ⟪samples μ U V x, samples μ U V y⟫ = ⟪x,y⟫ :=
  ((independent μ).embed_inner _ _).trans
    (TensorProduct.inner_mapIncl_mapIncl (localSpace μ U) (localSpace μ V) x y)

private theorem samples_norm (x : localSpace μ U ⊗[ℝ] localSpace μ V) :
    ‖samples μ U V x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, samples_inner]
  exact real_inner_self_eq_norm_sq x

namespace Comparison

variable (h : Comparison μ U V C)
include h

def bilinear : localSpace μ U →ₗ[ℝ] localSpace μ V →ₗ[ℝ] localSpace μ (U ∪ V) where
  toFun f := { toFun := h.pair f
               map_add' := h.pair_add_right f
               map_smul' := fun c g => h.pair_smul_right c f g }
  map_add' f f' := LinearMap.ext fun g => h.pair_add_left f f' g
  map_smul' c f := LinearMap.ext fun g => h.pair_smul_left c f g

/-- The joint law on a finite linear combination of elementary tensors. -/
def embed : localSpace μ U ⊗[ℝ] localSpace μ V →ₗ[ℝ] localSpace μ (U ∪ V) :=
  TensorProduct.lift h.bilinear

theorem embed_pair (f : localSpace μ U) (g : localSpace μ V) :
    h.embed (f ⊗ₜ[ℝ] g) = h.pair f g := rfl

theorem embed_dense : DenseRange h.embed := by
  let T := h.embed.range
  suffices H : ∀ x, x ∈ T.topologicalClosure from H
  exact h.induction (P := fun x => x ∈ T.topologicalClosure) T.isClosed_topologicalClosure
    (fun f g => T.le_topologicalClosure ⟨_, h.embed_pair f g⟩)
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun c _ => Submodule.smul_mem _ c)

private theorem sampling (x : localSpace μ U ⊗[ℝ] localSpace μ V) :
    ∃ F : TemperedField × TemperedField → ℝ,
      Measurable[(localField U).prod (localField V)] F ∧
      samples μ U V x =ᵐ[μ.toMeasure.prod μ.toMeasure] F ∧
      (h.embed x).val =ᵐ[μ.toMeasure] fun ω => F (ω,ω) := by
  induction x using TensorProduct.inductionOn with
  | tmul f g =>
    obtain ⟨F,hm,hp,hd⟩ := common_rep f g
    exact ⟨F,hm,hp,(h.pair_ae f g).trans hd⟩
  | add x y hx hy =>
    obtain ⟨F,hm,hp,hd⟩ := hx
    obtain ⟨G,hn,hq,he⟩ := hy
    rw [map_add, map_add]
    exact ⟨F+G,hm.add hn,(Lp.coeFn_add _ _).trans (hp.add hq),
      (Lp.coeFn_add _ _).trans (hd.add he)⟩

/-- Norm comparison holds on the tensor sum itself. -/
theorem embed_bound (x : localSpace μ U ⊗[ℝ] localSpace μ V) :
    ‖h.embed x‖ ≤ Real.sqrt C * ‖x‖ ∧ ‖x‖ ≤ Real.sqrt C * ‖h.embed x‖ := by
  obtain ⟨F,hm,hp,hd⟩ := h.sampling x
  have hf := (memLp_congr_ae hp).mp (Lp.memLp _)
  rw [← samples_norm x]
  change ‖(h.embed x).val‖ ≤ _ ∧ _ ≤ _ * ‖(h.embed x).val‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hp, eLpNorm_congr_ae hd]
  exact (h.norm hm hf).2

theorem pair_norm_le (f : localSpace μ U) (g : localSpace μ V) :
    ‖h.pair f g‖ ≤ Real.sqrt C * (‖f‖ * ‖g‖) := by
  simpa only [embed_pair, TensorProduct.norm_tmul] using (h.embed_bound (f ⊗ₜ[ℝ] g)).1

end Comparison

#check @Comparison.bilinear
#print axioms Comparison.bilinear
#check @Comparison.embed
#print axioms Comparison.embed
#check @Comparison.embed_pair
#print axioms Comparison.embed_pair
#check @Comparison.embed_dense
#print axioms Comparison.embed_dense
#check @Comparison.embed_bound
#print axioms Comparison.embed_bound
#check @Comparison.pair_norm_le
#print axioms Comparison.pair_norm_le

end StressTensor.IsingIII.EvenPair.Tensor
end
