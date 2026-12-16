module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith

/-! Split off a scalar direction with contractive coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open scoped RealInnerProductSpace

theorem plane (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ (Y : Submodule ℝ E) (P : E →ₗ[ℝ] Y) (L : E →ₗ[ℝ] ℝ),
      Module.finrank ℝ Y < Module.finrank ℝ E ∧
      (∀ x, ‖P x‖ ≤ ‖x‖) ∧ (∀ x, |L x| ≤ ‖x‖) ∧ (∀ x, ‖x‖ ≤ ‖P x‖ + |L x|) := by
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  let e := NormedSpace.normalize v
  have he : ‖e‖ = 1 := NormedSpace.norm_normalize hv
  let L := (innerSL ℝ e).toLinearMap
  have he' : L e = 1 := by
    change ⟪e,e⟫ = _
    rw [real_inner_self_eq_norm_sq,he,one_pow]
  let Y := LinearMap.ker L
  have hy : Y ≠ ⊤ := by
    intro h
    have hx : e ∈ Y := by rw [h]; trivial
    exact one_ne_zero (he'.symm.trans (LinearMap.mem_ker.mp hx))
  let Q : E →ₗ[ℝ] E := LinearMap.id - L.smulRight e
  have hq (x : E) : Q x ∈ Y := by
    change L (x - L x • e) = 0
    rw [map_sub,map_smul,smul_eq_mul,he',mul_one,sub_self]
  refine ⟨Y,Q.codRestrict Y hq,L,Submodule.finrank_lt hy,?_,?_,?_⟩
  · intro x
    change ‖x - ⟪e,x⟫ • e‖ ≤ ‖x‖
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x e,
      norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs]
    linarith only [sq_nonneg ⟪x,e⟫]
  · intro x
    change |⟪e,x⟫| ≤ ‖x‖
    simpa [he] using abs_real_inner_le_norm e x
  intro x
  change ‖x‖ ≤ ‖x - L x • e‖ + |L x|
  have h := norm_add_le (x-L x • e) (L x • e)
  rwa [sub_add_cancel,norm_smul,he,mul_one,Real.norm_eq_abs] at h

end UniqueCFT.Rigidity.Velocity.Circuit
end
