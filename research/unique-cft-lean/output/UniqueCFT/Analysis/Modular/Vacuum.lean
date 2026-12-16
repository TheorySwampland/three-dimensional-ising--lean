module

public import UniqueCFT.Analysis.Modular.Flow
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Calculus.MeanValue

/-! A vector common to the standard subspace and its symplectic
complement is fixed by the modular group. The eigenvector calculation
uses polynomial approximation for a bounded self-adjoint operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter ClosedSubmodule
open scoped Topology InnerProductSpace ContinuousFunctionalCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem mem_real_spectrum {C : E →L[ℂ] E} {s : ℝ} {x : E}
    (hx : x ≠ 0) (he : C x = s • x) : s ∈ spectrum ℝ C := by
  rw [spectrum.mem_iff]
  intro hu
  obtain ⟨B, hB⟩ := hu.exists_left_inv
  have h := DFunLike.congr_fun hB x
  rw [mul_apply_eq_comp, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    he, sub_self, map_zero] at h
  exact hx h.symm

private theorem cfcHom_eigen {C : E →L[ℂ] E} (hc : IsSelfAdjoint C)
    {s : spectrum ℝ C} {x : E} (he : C x = (s.val : ℝ) • x)
    (f : C(spectrum ℝ C, ℝ)) : cfcHom hc f x = f s • x := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    change cfcHom hc (algebraMap ℝ _ r) x = r • x
    rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  | id => rw [cfcHom_id]; exact he
  | star_id =>
    rw [map_star, cfcHom_id, hc.star_eq]
    exact he
  | add f g hf hg =>
    rw [map_add, add_apply, hf, hg, ContinuousMap.add_apply, add_smul]
  | mul f g hf hg =>
    rw [map_mul, mul_apply_eq_comp, hg, ← Complex.coe_smul, map_smul, hf,
      Complex.coe_smul, ContinuousMap.mul_apply, mul_comm, mul_smul]
  | frequently f hf =>
    have h₁ : Continuous (fun g : C(spectrum ℝ C, ℝ) => (cfcHom hc g) x) :=
      (cfcHom_continuous hc).clm_apply continuous_const
    have h₂ : Continuous (fun g : C(spectrum ℝ C, ℝ) => g s • x) := by fun_prop
    by_contra hne
    apply hf
    filter_upwards [(h₁.sub h₂).continuousAt.eventually_ne (sub_ne_zero.mpr hne)] with g hg
    exact fun hh => hg (sub_eq_zero.mpr hh)

theorem cfc_eigen {C : E →L[ℂ] E} (hc : IsSelfAdjoint C)
    {s : ℝ} {x : E} (he : C x = s • x) {f : ℝ → ℝ} (hf : Continuous f) :
    cfc f C x = f s • x := by
  by_cases hx : x = 0
  · rw [hx, map_zero, smul_zero]
  rw [cfc_apply f C hc hf.continuousOn]
  exact cfcHom_eigen hc (s := ⟨s, mem_real_spectrum hx he⟩) he _

variable {S : StandardSubspace E} {x : E}

theorem vacuum_eigen (h : x ∈ S.toClosedSubmodule) (hk : x ∈ S.toClosedSubmodule.symplComp) :
    transform S x = (1/2 : ℝ) • x := by
  have h₁ := proj_eq_self.mpr hk
  rw [symplComp, proj_perp] at h₁
  have h₂ : proj S.toClosedSubmodule.mulI x = 0 := by
    exact sub_eq_self.mp h₁
  rw [transform_apply, proj_eq_self.mpr h, h₂, add_zero]

theorem generator_vacuum (h : x ∈ S.toClosedSubmodule) (hk : x ∈ S.toClosedSubmodule.symplComp)
    (n : ℕ) : generator S n x = 0 := by
  rw [generator, cfc_eigen (transform_selfAdjoint S) (vacuum_eigen h hk) (frequency_continuous n),
    frequency, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, zero_div, zero_smul]

theorem approx_vacuum (h : x ∈ S.toClosedSubmodule) (hk : x ∈ S.toClosedSubmodule.symplComp)
    (n : ℕ) (t : ℝ) : approx S n t x = x := by
  have hd (s : ℝ) : HasDerivAt (fun u => approx S n u x) (0 : E) s := by
    have he := ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const (Complex.I • generator S n) s)
    change HasDerivAt (fun u => approx S n u x) ((approx S n s * (Complex.I • generator S n)) x) s
      at he
    rwa [mul_apply_eq_comp, smul_apply, generator_vacuum h hk, smul_zero, map_zero] at he
  exact (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0).trans (by rw [approx_zero, one_apply_eq_self])

/-- The cyclic separating vacuum is fixed whenever it lies in both real
subspaces. This does not use any modular automorphism assertion. -/
theorem motion_vacuum (h : x ∈ S.toClosedSubmodule) (hk : x ∈ S.toClosedSubmodule.symplComp)
    (t : ℝ) : motion S t x = x :=
  tendsto_nhds_unique (tendsto_orbit S t x)
    (tendsto_const_nhds.congr fun n => (approx_vacuum h hk n t).symm)

end UniqueCFT.Modular
end
