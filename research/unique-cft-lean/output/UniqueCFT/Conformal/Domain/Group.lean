module

public import OSReconstruction.vNA.Unbounded.StoneTheorem

/-! The Stone generator in the OS reconstruction library, with a
total function for use in graph estimates. Its value away from the
generator domain is never used in a graph argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (U : OneParameterUnitaryGroup E)

/-- The sign convention is U(t) = exp(itH). -/
def energy (x : E) : E := Complex.I⁻¹ • deriv (fun t => U.U t x) 0

theorem norm_orbit (t : ℝ) (x : E) : ‖U.U t x‖ = ‖x‖ := by
  have h : (U.U t).adjoint (U.U t x) = x := by
    change ((U.U t).adjoint.comp (U.U t)) x = x
    rw [U.unitary_left]
    rfl
  have hi : ⟪U.U t x, U.U t x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, h]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [inner_self_eq_norm_sq] using congrArg (RCLike.re (K := ℂ)) hi

theorem mem_generatorDomain_of_hasDerivAt {x v : E}
    (hd : HasDerivAt (fun t => U.U t x) v 0) : x ∈ U.generatorDomain := by
  refine ⟨Complex.I⁻¹ • v, ?_⟩
  simpa only [zero_add, U.zero, one_apply_eq_self] using
    hd.tendsto_slope_zero.const_smul Complex.I⁻¹

theorem hasDerivAt_orbit {x : E} (hx : x ∈ U.generatorDomain) :
    HasDerivAt (fun t => U.U t x) (Complex.I • U.generatorApply x hx) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add, U.zero, one_apply_eq_self,
    smul_inv_smul₀ Complex.I_ne_zero] using (U.generatorApply_spec x hx).const_smul Complex.I

theorem energy_eq_generatorApply {x : E} (hx : x ∈ U.generatorDomain) :
    energy U x = U.generatorApply x hx := by
  rw [energy, (hasDerivAt_orbit U hx).deriv, inv_smul_smul₀ Complex.I_ne_zero]

theorem energy_eq_generator (x : U.generator.domain) : energy U x.val = U.generator x := by
  have hx : x.val ∈ U.generatorDomain := by
    rw [← U.generatorDomainSubmodule_carrier]
    exact x.property
  exact energy_eq_generatorApply U hx

theorem hasDerivAt_energy {x : E} (hx : x ∈ U.generatorDomain) :
    HasDerivAt (fun t => U.U t x) (Complex.I • energy U x) 0 := by
  rw [energy_eq_generatorApply U hx]
  exact hasDerivAt_orbit U hx

theorem energy_sub {x y : E} (hx : x ∈ U.generatorDomain) (hy : y ∈ U.generatorDomain) :
    energy U (x - y) = energy U x - energy U y := by
  have hd := (hasDerivAt_energy U hx).fun_sub (hasDerivAt_energy U hy)
  simp only [energy, map_sub, ← smul_sub] at hd ⊢
  rw [hd.deriv]
  simp only [smul_sub, smul_inv_smul₀ Complex.I_ne_zero]

theorem hasDerivAt_energy_at {x : E} (hx : x ∈ U.generatorDomain) (t : ℝ) :
    HasDerivAt (fun s => U.U s x) (Complex.I • U.U t (energy U x)) t := by
  have hd := (U.U t).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt 0
    (hasDerivAt_energy U hx)
  change HasDerivAt (fun s => U.U t (U.U s x)) (U.U t (Complex.I • energy U x)) 0 at hd
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_apply, zero_add, U.zero, U.add, one_apply_eq_self,
    ContinuousLinearMap.comp_apply, map_smul] using
    hd.tendsto_slope_zero

end UniqueCFT.Diamond.Domain
end
