module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryCone
public import UniqueCFT.Field.GNS.Test
import IsingI.Cluster

/-! Prepending a real letter to general joint tests. The symmetry of
the field is first a word identity and then extends in both variables
by Schwartz tensor density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped InnerProductSpace

variable {m n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}

def prependTest (f : RealTest) {m : ℕ} : Test 2 m →L[ℂ] Test 2 (m+1) :=
  SchwartzMap.prependFieldCLMRight (SchwartzMap.postcompCLM Complex.ofRealCLM f)

theorem prependTest_apply (f : RealTest) (ψ : Test 2 m) (x : Config 2 (m+1)) :
    prependTest f ψ x = (f (x 0) : ℂ) * ψ (Fin.tail x) := by
  rw [prependTest, SchwartzMap.prependFieldCLMRight_apply, SchwartzMap.prependField_apply]
  rfl

variable (h : Pair E R)

theorem Pair.joint_tensor (v : List RealTest) :
    h.joint _ (tensor v) = vector R v := by
  apply h.realization.injective
  rw [h.realization_joint, h.realization_vector]

theorem Pair.joint_prepend (f : RealTest) (v : List RealTest) :
    h.joint _ (prependTest f (tensor v)) = vector R (f :: v) := by
  rw [← h.joint_tensor (f :: v), tensor_cons]
  rfl

theorem Pair.joint_prepend_ofFn (f : RealTest) {v : Fin m → RealTest} {ψ : Test 2 m}
    (hψ : ∀ x, ψ x = ((∏ i, v i (x i) : ℝ) : ℂ)) :
    h.joint _ (prependTest f ψ) = vector R (f :: List.ofFn v) := by
  have ht (x : Config 2 (m+1)) :
      prependTest f ψ x = ((∏ i, (Fin.cons f v : Fin (m+1) → RealTest) i (x i) : ℝ) : ℂ) := by
    rw [prependTest_apply, hψ, Fin.prod_univ_succ, Complex.ofReal_mul, Fin.cons_zero]
    simp only [Fin.cons_succ, Fin.tail]
  rw [h.joint_ofFn _ _ ht, List.ofFn_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]

private theorem tensor_induction {P : Test 2 n → Prop} (hc : IsClosed {φ | P φ})
    (ht : ∀ (φ : Test 2 n) (u : Fin n → RealTest),
      (∀ x, φ x = ((∏ i, u i (x i) : ℝ) : ℂ)) → P φ)
    (hz : P 0) (ha : ∀ φ ψ, P φ → P ψ → P (φ+ψ))
    (hs : ∀ c : ℂ, ∀ φ, P φ → P (c • φ)) (φ : Test 2 n) : P φ := by
  refine hc.closure_subset_iff.mpr ?_ (IsingI.schwartzTensorDensity n φ)
  intro ψ hψ
  change P ψ
  induction hψ using Submodule.span_induction with
  | mem x hx => obtain ⟨u,hu⟩ := hx; exact ht x u hu
  | zero => exact hz
  | add x y _ _ hx hy => exact ha _ _ hx hy
  | smul c x _ hx => exact hs c x hx

theorem Pair.joint_prepend_symmetric (f : RealTest) (φ : Test 2 n) (ψ : Test 2 m) :
    ⟪h.joint n φ,h.joint (m+1) (prependTest f ψ)⟫_ℂ =
      ⟪h.joint (n+1) (prependTest f φ),h.joint m ψ⟫_ℂ := by
  induction φ using tensor_induction with
  | hc => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hz => simp
  | ha x y hx hy => rw [map_add, map_add, map_add, inner_add_left, inner_add_left, hx, hy]
  | hs c x hx => rw [map_smul, map_smul, map_smul, inner_smul_left, inner_smul_left, hx]
  | ht φ u hu =>
    induction ψ using tensor_induction with
    | hc => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hz => simp
    | ha x y hx hy => rw [map_add, map_add, map_add, inner_add_right, inner_add_right, hx, hy]
    | hs c x hx => rw [map_smul, map_smul, map_smul, inner_smul_right, inner_smul_right, hx]
    | ht ψ v hv =>
      rw [h.joint_prepend_ofFn f hu, h.joint_prepend_ofFn f hv,
        h.joint_ofFn u _ hu, h.joint_ofFn v _ hv, inner_vector, inner_vector,
        List.reverse_cons, List.append_assoc, List.singleton_append]

end UniqueCFT.GNS.Spectrum.Wick
end
