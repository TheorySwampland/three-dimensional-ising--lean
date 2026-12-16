module

public import UniqueCFT.Lattice.Report.Profile.PairLimit
public import UniqueCFT.Lattice.Report.Arc.Far.BundleDerivative

/-! Compatibility of the physical pair with a homomorphism of the
coefficient algebras. The comparison is exact at every lattice scale
before passing to the bilinear limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Null Arc Rigidity.Profile

variable {A B Y E E' : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup E] [Module A E] [Module ℝ E]
    [AddCommGroup E'] [Module B E'] [Module ℝ E']
    {C : E ≃ₗ[A] E} {C' : E' ≃ₗ[B] E'} (T : E →ₗ[ℝ] E')

omit [Algebra ℝ A] [Algebra ℝ B] in
theorem inverse_power_map (hC : ∀ u, T (C u) = C' (T u)) (j : ℕ) (u : E) :
    T ((C.symm.toLinearMap ^ j) u) = (C'.symm.toLinearMap ^ j) (T u) := by
  induction j with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,LinearEquiv.coe_coe,
      LinearEquiv.coe_coe,← ih]
    exact C'.injective (by rw [← hC,C.apply_symm_apply,C'.apply_symm_apply])

variable [FiniteDimensional ℝ B] {ℓ : Local A Y →ₗ[A] A} {ℓ' : Local B Y →ₗ[B] B}
    {J : E →ₗ[A] Local A Y} {J' : E' →ₗ[B] Local B Y}
    (π : A →ₐ[ℝ] B)

theorem product_map (F G : Local A Y) :
    π.toLinearMap.rTensor _ (prod A Y F G) =
      prod B Y (π.toLinearMap.rTensor _ F) (π.toLinearMap.rTensor _ G) := by
  refine eval_ext fun x => ?_
  simp only [Differential.eval_tensor,eval_prod,AlgHom.toLinearMap_apply,map_mul]

variable {T π}

theorem pairSample_map (π : A →ₐ[ℝ] B) (T : E →ₗ[ℝ] E')
    (hℓ : ∀ F, π (ℓ F) = ℓ' (π.toLinearMap.rTensor _ F))
    (hJ : ∀ u, π.toLinearMap.rTensor _ (J u) = J' (T u))
    (hC : ∀ u, T (C u) = C' (T u)) (n : ℕ) (p : Point (Fin 3)) (j : ℕ) (u v : E) :
    π (pairSample ℓ J C n p j u v) = pairSample ℓ' J' C' n p j (T u) (T v) := by
  rw [pairSample_apply,pairSample_apply,hℓ,product_map,Far.tensor_shift,hJ,hJ,
    inverse_power_map T hC,inverse_power_map T hC]

theorem PairLimit.map {n : ℕ} {p : Point (Fin 3)}
    {H : E →ₗ[A] E →ₗ[A] A} {H' : E' →ₗ[B] E' →ₗ[B] B}
    (h : PairLimit ℓ J C n p H) (h' : PairLimit ℓ' J' C' n p H')
    (π : A →ₐ[ℝ] B) (T : E →ₗ[ℝ] E')
    (hℓ : ∀ F, π (ℓ F) = ℓ' (π.toLinearMap.rTensor _ F))
    (hJ : ∀ u, π.toLinearMap.rTensor _ (J u) = J' (T u))
    (hC : ∀ u, T (C u) = C' (T u)) (u v : E) :
    π (H u v) = H' (T u) (T v) := by
  refine RowLimit.unique ?_ (h' (T u) (T v))
  intro l
  exact (h u v (l.comp π.toLinearMap)).congr fun j =>
    congrArg l (pairSample_map π T hℓ hJ hC n p j u v)

end UniqueCFT.Report.Profile
end
