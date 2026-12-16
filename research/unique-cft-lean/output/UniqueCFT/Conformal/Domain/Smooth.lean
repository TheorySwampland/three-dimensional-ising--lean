module

public import UniqueCFT.Conformal.Domain.Mollify

/-! Fifth-order heat approximation of an already smooth vector. Unlike
the estimate obtained by moving derivatives to the time test, this
one is uniform while the extra time smoothing is removed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {x : E}

/-- Real-time smoothness of a vector. -/
def SmoothVector (U : OneParameterUnitaryGroup E) (x : E) : Prop :=
  ContDiff ℝ ∞ (fun t => U.U t x)

def velocity (U : OneParameterUnitaryGroup E) (x : E) := Complex.I • energy U x

theorem SmoothVector.mem (h : SmoothVector U x) : x ∈ U.generatorDomain :=
  mem_generatorDomain_of_hasDerivAt U (h.differentiable (by simp) 0).hasDerivAt

theorem SmoothVector.velocity_mem (h : SmoothVector U x) :
    SmoothVector U (velocity U x) := by
  have he : deriv (fun t => U.U t x) = fun t => U.U t (velocity U x) := by
    funext t
    rw [(hasDerivAt_energy_at U h.mem t).deriv, velocity, map_smul]
  unfold SmoothVector
  rw [← he]
  exact (contDiff_infty_iff_deriv.mp h).2

theorem SmoothVector.difference_velocity (h : SmoothVector U x) (S : Heat U)
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    HasDerivAt (fun s => U.U s (S.difference t j x)) (S.difference t j (velocity U x)) 0 := by
  simp_rw [← S.difference_orbit ht]
  exact (S.difference t j).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_energy U h.mem)

theorem SmoothVector.norm_difference (h : SmoothVector U x) (S : Heat U)
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    ‖S.difference t j x‖ ≤ t^j * ‖(velocity U)^[j] x‖ := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hd := h.difference_velocity S ht j
    have he : energy U (S.difference t j x) = Complex.I⁻¹ • S.difference t j (velocity U x) := by
      rw [energy, hd.deriv]
    rw [Heat.difference_succ]
    refine (S.sub_le ht (mem_generatorDomain_of_hasDerivAt U hd)).trans ?_
    rw [he, norm_smul, norm_inv, Complex.norm_I, inv_one, one_mul]
    refine (mul_le_mul_of_nonneg_left (ih h.velocity_mem) ht).trans_eq ?_
    rw [Function.iterate_succ_apply, pow_succ]
    ring

/-- The bound depends on the original vector, not the extra smoothing width. -/
theorem SmoothVector.norm_difference_window (hx : SmoothVector U x) (S : Heat U)
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (h : ℝ) :
    ‖S.difference t j (window U f h x)‖ ≤
      (∫ s : ℝ, |f s|) * (t^j * ‖(velocity U)^[j] x‖) := by
  rw [S.difference_window ht j hf hc]
  exact (norm_window U f h _).trans (mul_le_mul_of_nonneg_left (hx.norm_difference S ht j)
    (integral_nonneg fun _ => abs_nonneg _))

end UniqueCFT.Diamond.Domain
end
