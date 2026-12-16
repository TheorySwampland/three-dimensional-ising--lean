module

public import UniqueCFT.Lattice.Report.Profile.Many
public import UniqueCFT.Lattice.Report.Profile.ManyLimit
public import UniqueCFT.Analysis.Rigidity.Profile.Separation
public import UniqueCFT.Analysis.Rigidity.Arc.Banach

/-! The convergence given by a many-slot scheme is exactly convergence
of the vacuum readings of the normalized lattice samples. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Null Arc Rigidity.Profile Filter
open scoped Topology

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A Y H E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup H] [Module ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Module A E] [IsScalarTower ℝ A E]

local instance (priority := high) manyOutputGroup : NormedAddCommGroup A :=
  Rigidity.Arc.inducedGroup A
local instance (priority := high) manyOutputSpace : NormedSpace ℝ A :=
  Rigidity.Arc.inducedSpace A

variable {n : ℕ} {x : Config ι} {L : Local A Y →ₗ[A] Mark A H}
    {D : Mark A H →ₗ[ℝ] A} {ℓ : Local A Y →ₗ[A] A} {J : E →ₗ[A] Local A Y}
    {C : E ≃ₗ[A] E} {Γ : E ≃L[ℝ] E}

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] [IsScalarTower ℝ A E] [Algebra ℝ A] in
private theorem iterate_inv (hΓ : ∀ u, Γ u = C u) (j : ℕ) (u : E) :
    (Γ.symm.toContinuousLinearMap^j) u = (C.symm.toLinearMap^j) u := by
  induction j with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,
      ContinuousLinearEquiv.coe_coe,LinearEquiv.coe_coe]
    apply C.injective
    rw [← hΓ,ContinuousLinearEquiv.apply_symm_apply,C.apply_symm_apply]

theorem ManyLimit.of_scheme (hs : Scheme (V := ContinuousMultilinearMap ℝ (fun _ : ι => E) A)
    n (separation ι) (manyCoupling (fun _ => Γ) (ContinuousLinearEquiv.refl ℝ A))
    (fun z => many L D (fun _ => J.restrictScalars ℝ) z))
    (he : ∀ F, D (L F) = ℓ F) (hΓ : ∀ u, Γ u = C u) (hx : x ∈ (separation ι).region) :
    ManyLimit ℓ J C n x (Rigidity.Profile.kernel (V := ContinuousMultilinearMap ℝ (fun _ : ι => E) A) n
      (manyCoupling (fun _ : ι => Γ) (ContinuousLinearEquiv.refl ℝ A))
      (fun z => many L D (fun _ => J.restrictScalars ℝ) z) x) := by
  intro u l
  refine ((l.toContinuousLinearMap.continuous.tendsto _).comp
    ((hs.limit hx).eval_const u)).congr fun j => ?_
  have hr : (ContinuousLinearEquiv.refl ℝ A).toContinuousLinearMap = 1 := rfl
  simp only [Function.comp_apply,normalized,
    manyCoupling_iterate_inv,hr,one_pow,one_apply_eq_self,many_apply,
    LinearMap.restrictScalars_apply,he,iterate_inv hΓ]
  rfl

end UniqueCFT.Report.Profile
end
