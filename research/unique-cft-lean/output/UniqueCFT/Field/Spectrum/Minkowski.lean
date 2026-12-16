module

public import UniqueCFT.Field.Spectrum.Reflection
public import UniqueCFT.Field.GNS.Time
import IsingI.Cluster

/-! Homogeneous joint Wightman test vectors, in the same GNS completion
as real words. Their translation is simultaneous translation of all
coordinates, with no extra Fourier normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Pair

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {n m : ℕ} {E : Euclidean 2} {R : WightmanFamily 2} (h : Pair E R)

def joint (n : ℕ) : Test 2 n →L[ℂ] space R :=
  h.realization.toContinuousLinearMap.adjoint.comp (h.boundaryMap n)

theorem realization_joint (φ : Test 2 n) : h.realization (h.joint n φ) = h.boundary φ := by
  obtain ⟨x,hx⟩ := h.boundary_mem_range φ
  have he : h.joint n φ = x := by
    apply ext_inner_left ℂ
    intro y
    rw [joint, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪h.realization y,h.boundary φ⟫_ℂ = _
    rw [← hx, h.realization.inner_map_map]
  rw [he, hx]

theorem joint_ofFn (f : Fin n → Letter 2) (φ : Test 2 n)
    (hφ : ∀ x, φ x = ((∏ i, f i (x i) : ℝ) : ℂ)) :
    h.joint n φ = vector R (List.ofFn f) := by
  apply h.realization.injective
  rw [h.realization_joint, h.realization_ofFn f φ hφ]

theorem joint_eq_ket {φ : Test 2 n} {f : Source 2 n} (hf : Matches f φ) :
    h.joint n φ = h.ket f := by
  apply h.realization.injective
  rw [h.realization_joint, h.realization_ket, h.boundary_eq_source hf]

theorem inner_joint (φ : Test 2 n) (ψ : Test 2 m) :
    ⟪h.joint n φ,h.joint m ψ⟫_ℂ = R.W (n+m) (φ.conjTensorProduct ψ) := by
  rw [← h.realization.inner_map_map, h.realization_joint, h.realization_joint, h.inner_boundary]

theorem translation_joint (a : Point 2) (φ : Test 2 n) :
    translation R a (h.joint n φ) =
      h.joint n (φ.compSubConstCLM ℂ (fun _ => a)) := by
  let A := (translation R a).comp (h.joint n)
  let B := (h.joint n).comp (SchwartzMap.compSubConstCLM ℂ (fun _ => a))
  have he : A = B := by
    apply ContinuousLinearMap.ext
    intro g
    refine (isClosed_eq A.continuous B.continuous).closure_subset_iff.mpr
      ?_ (IsingI.schwartzTensorDensity n g)
    intro ψ hψ
    change A ψ = B ψ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨f,hf⟩ := hψ
      change translation R a (h.joint n ψ) =
        h.joint n (ψ.compSubConstCLM ℂ (fun _ => a))
      rw [h.joint_ofFn f ψ hf, translation_vector, List.map_ofFn]
      exact (h.joint_ofFn (shift a ∘ f) _ (fun x => by
        rw [SchwartzMap.compSubConstCLM_apply, hf]
        rfl)).symm
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, map_smul, hx]
  exact DFunLike.congr_fun he φ

end UniqueCFT.GNS.Spectrum.Wick.Pair
end
