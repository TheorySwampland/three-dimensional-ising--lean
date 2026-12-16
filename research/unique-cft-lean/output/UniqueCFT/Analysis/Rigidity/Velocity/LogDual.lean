module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! A bound against unit annihilators of the logarithmic differentials
gives a simultaneous error estimate by orthogonal projection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {C : ℝ}

private theorem projected (A : E →ₗ[ℝ] EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (hC : 0 ≤ C)
    (h : ∀ w : EuclideanSpace ℝ ι, ‖w‖ = 1 → (∀ v, ⟪w,A v⟫ = 0) → ⟪w,y⟫ ≤ C) :
    ∃ v : E, ‖y-A v‖ ≤ C := by
  let P := LinearMap.range A
  obtain ⟨v,hv⟩ := P.starProjection_apply_mem y
  refine ⟨v,?_⟩
  change A v = P.starProjection y at hv
  rw [hv]
  let z := y-P.starProjection y
  have hz (u : EuclideanSpace ℝ ι) (hu : u ∈ P) : ⟪z,u⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero y u hu
  rcases (norm_nonneg z).eq_or_lt with he|he
  · exact he.ge.trans hC
  have hw : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr he.le),inv_mul_cancel₀ he.ne']
  have hh := h _ hw fun u => by
    rw [real_inner_smul_left,hz _ (LinearMap.mem_range_self A u),mul_zero]
  have hy : ⟪z,y⟫ = ‖z‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    conv_rhs => rhs; change y-P.starProjection y
    rw [inner_sub_right,hz _ (P.starProjection_apply_mem _),sub_zero]
  rwa [real_inner_smul_left,hy,sq,←mul_assoc,inv_mul_cancel₀ he.ne',one_mul] at hh

theorem dual (L : ι → E →L[ℝ] ℝ) (s : ι → ℝ) (hC : 0 ≤ C)
    (h : ∀ w : ι → ℝ, (∑ i, (w i)^2) ≤ 1 →
      (∑ i, (w i/s i) • L i) = 0 → |∑ i, w i * Real.log (s i)| ≤ C) :
    ∃ v : E, ∀ i, |L i v / s i - Real.log (s i)| ≤ C := by
  let A : E →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun v := WithLp.toLp 2 fun i => L i v / s i
      map_add' x y := by ext i; simp [add_div]
      map_smul' c x := by ext i; simp [mul_div_assoc] }
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => Real.log (s i)
  have ha (w : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) (hu : ∀ v, ⟪w,A v⟫ = 0) :
      ⟪w,y⟫ ≤ C := by
    have hs : (∑ i, (w i)^2) ≤ 1 := by rw [←EuclideanSpace.real_norm_sq_eq,hw,one_pow]
    have hl : (∑ i, (w i/s i) • L i) = 0 := by
      ext v
      rw [sum_apply]
      have hv := hu v
      rw [PiLp.inner_apply] at hv
      simpa only [smul_apply,smul_eq_mul,zero_apply,
        Real.inner_apply,mul_comm,div_mul_eq_mul_div,mul_div_assoc,A,
        LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp] using hv
    rw [PiLp.inner_apply]
    simpa only [Real.inner_apply,y,WithLp.ofLp_toLp,mul_comm] using (le_trans
      (le_abs_self _) (h _ hs hl))
  obtain ⟨v,hv⟩ := projected A y hC ha
  refine ⟨v,fun i => ?_⟩
  rw [abs_sub_comm,←Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (y-A v) i).trans hv

end UniqueCFT.Rigidity.Velocity.LogBound
end
