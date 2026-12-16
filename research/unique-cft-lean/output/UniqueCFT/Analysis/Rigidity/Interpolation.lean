module

public import UniqueCFT.Analysis.Rigidity.InterpolationScale
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolating the actual two-point derivative

The fitted maps and their limiting derivative are tested only on
the given set. At each nonzero distance choose one truncation for
both points. This controls the two value errors, the linearization
error and the error in the derivative without leaving the set.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Metric Set Asymptotics
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} {q : E} {T : E → F} {Q : ℕ → E → F}
    {D : ℕ → E → E →L[ℝ] F} {A : E → E →L[ℝ] F} {B ρ w : ℝ}

omit [NormedSpace ℝ F] in
private theorem sum_error {x y u v a b : F} {ε : ℝ} (hu : ‖u-x‖ ≤ ε) (hv : ‖v-y‖ ≤ ε)
    (hr : ‖u-v-a‖ ≤ ε) (hd : ‖a-b‖ ≤ 2*ε) : ‖x-y-b‖ ≤ 5*ε := by
  rw [norm_sub_rev] at hu
  rw [show x-y-b = ((x-u)+(v-y)) + (u-v-a) + (a-b) by abel]
  exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le hu hv) hr) hd).trans_eq
    (by ring)

theorem strict_of_interpolation_power (m : ℕ) (hq : q ∈ K)
    (hB : 0 ≤ B) (hr : 0 < ρ) (hw : 1 ≤ w) (hp : ρ*w < 1)
    (h₀ : ∀ j, ContinuousOn (D j) K) (h₁ : TendstoUniformlyOn D A atTop K)
    (h₂ : ∀ j x, x ∈ K → ‖Q j x - T x‖ ≤ B*ρ^j)
    (h₃ : ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖Q j y - Q j x - D j x (y-x)‖ ≤ B*((j:ℝ)+2)^m*w^j*‖y-x‖^2) :
    HasFDerivAtFilter T (A q) (𝓝[K] q ×ˢ 𝓝[K] q) := by
  have ha := h₁.continuousOn (Eventually.of_forall h₀).frequently
  rw [← nhdsWithin_prod_eq]
  apply HasFDerivAtFilter.of_isLittleO
  refine isLittleO_iff.mpr fun ε he => ?_
  let η := ε/5
  have hη : 0 < η := div_pos he (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h₁ η hη)
  obtain ⟨δ,hδ,hd⟩ := interpolation_scale hB hr hw hp m N hη
  obtain ⟨r,hrr,hx⟩ := Metric.continuousWithinAt_iff.mp (ha q hq) η hη
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (q,q) (lt_min hrr (half_pos hδ)))] with z hz hz'
  obtain ⟨y,x⟩ := z
  change y ∈ K ∧ x ∈ K at hz
  change max (dist y q) (dist x q) < min r (δ/2) at hz'
  have h₄ := (lt_min_iff.mp hz').1
  obtain ⟨hy',hx'⟩ := max_lt_iff.mp (lt_min_iff.mp hz').2
  dsimp only
  by_cases hyx : y = x
  · simp [hyx]
  have hd' : ‖y-x‖ < δ := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right y x q).trans_lt (by linarith only [hy',hx'])
  obtain ⟨j,hj,hval,herr⟩ := hd _ (norm_sub_pos_iff.mpr hyx) hd'
  have ht : ‖D j x-A q‖ ≤ 2*η := by
    rw [← dist_eq_norm]
    have h₅ := hx hz.2 ((le_max_right _ _).trans_lt h₄)
    have h₆ := hN j hj x hz.2
    rw [dist_comm] at h₆
    exact (dist_triangle (D j x) (A x) (A q)).trans (by linarith only [h₅,h₆])
  have hl : ‖D j x (y-x) - A q (y-x)‖ ≤ 2*(η*‖y-x‖) := by
    rw [← sub_apply,← mul_assoc]
    exact ((D j x - A q).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  exact (sum_error ((h₂ j _ hz.1).trans hval) ((h₂ j _ hz.2).trans hval)
    ((h₃ j x hz.2 y hz.1).trans herr) hl).trans_eq (by unfold η; ring)

theorem strict_of_interpolation (hq : q ∈ K)
    (hB : 0 ≤ B) (hr : 0 < ρ) (hw : 1 ≤ w) (hp : ρ*w < 1)
    (h₀ : ∀ j, ContinuousOn (D j) K) (h₁ : TendstoUniformlyOn D A atTop K)
    (h₂ : ∀ j x, x ∈ K → ‖Q j x - T x‖ ≤ B*ρ^j)
    (h₃ : ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖Q j y - Q j x - D j x (y-x)‖ ≤ B*((j:ℝ)+2)^6*w^j*‖y-x‖^2) :
    HasFDerivAtFilter T (A q) (𝓝[K] q ×ˢ 𝓝[K] q) :=
  strict_of_interpolation_power 6 hq hB hr hw hp h₀ h₁ h₂ h₃

end UniqueCFT.Rigidity
end
