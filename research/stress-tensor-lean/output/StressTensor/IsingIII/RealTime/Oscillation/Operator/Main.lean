module

public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Kernel
public import StressTensor.IsingIII.RealTime.Band.Resolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A spacetime-smeared band of a point form on the original Hilbert
space. Strong integration is performed on vectors. The resulting bounded
operator retains both projections and the full off-diagonal decay. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Oscillation

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
open QFTInfra.Foundation UniqueCFT.Diamond UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped SchwartzMap
open UniqueCFT.GNS.Spectrum
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {K : ℝ}

variable (hU : PositiveSpectrum U) (i l : ℕ) (A : Place → E →L[ℂ] E)
    (ha : ∀ x, Continuous (fun y => A y x)) (hb : ∀ y, ‖A y‖ ≤ K)
    (f : 𝓢(Point 2, ℂ))

include hU ha hb in
theorem integrated_norm (N : ℕ) (z : E) :
    ‖∫ q, trajectory U i l A f z q ∂(volume.prod volume)‖ ≤
      decayCost N * testSize N f * K / Schur.gap i l ^ N * ‖Band.proj U l z‖ := by
  let v := ∫ q, trajectory U i l A f z q ∂(volume.prod volume)
  let b := decayCost N * testSize N f * K / Schur.gap i l ^ N
  have hB : 0 ≤ b :=
    div_nonneg (mul_nonneg (mul_nonneg (decayCost_nonneg N) (testSize_nonneg N f))
      (bound_nonneg hb)) (pow_pos (Schur.gap_pos i l) N).le
  change ‖v‖ ≤ b * ‖Band.proj U l z‖
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact mul_nonneg hB (norm_nonneg _)
  have ht : ‖⟪v, v⟫_ℂ‖ ≤ b * ‖Band.proj U i v‖ * ‖Band.proj U l z‖ := by
    rw [integrated_inner U i l A ha hb f v z]
    exact spacetime_bound hU i l N A hb f v z
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq] at ht
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  rw [← mul_assoc, mul_comm ‖v‖ b]
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Band.norm_proj _ _ _) hB) (norm_nonneg _))

def operator (hU : PositiveSpectrum U) (i l : ℕ) (A : Place → E →L[ℂ] E)
    (ha : ∀ x, Continuous (fun y => A y x)) (hb : ∀ y, ‖A y‖ ≤ K)
    (f : 𝓢(Point 2, ℂ)) : E →L[ℂ] E :=
  LinearMap.mkContinuous ({
    toFun := fun z => ∫ q, trajectory U i l A f z q ∂(volume.prod volume)
    map_add' := by
      intro z w
      rw [← integral_add (trajectory_integrable U i l A ha hb f z)
        (trajectory_integrable U i l A ha hb f w)]
      simp only [trajectory, map_add, smul_add]
    map_smul' := by
      intro c z
      simp only [trajectory, map_smul, smul_comm _ c, RingHom.id_apply, integral_smul]
  } : E →ₗ[ℂ] E)
    (decayCost 0 * testSize 0 f * K / Schur.gap i l ^ 0)
    (fun z => (integrated_norm hU i l A ha hb f 0 z).trans
      (mul_le_mul_of_nonneg_left (Band.norm_proj U l z)
        (div_nonneg (mul_nonneg (mul_nonneg (decayCost_nonneg _) (testSize_nonneg _ _))
          (bound_nonneg hb)) (pow_pos (Schur.gap_pos i l) _).le)))

theorem operator_apply (z : E) :
    operator hU i l A ha hb f z = ∫ q, trajectory U i l A f z q ∂(volume.prod volume) := rfl

theorem operator_inner (x z : E) :
    ⟪x, operator hU i l A ha hb f z⟫_ℂ =
      ∫ y, ∫ t, f (Plane.join t y) *
        ⟪U.U (-t) (Band.proj U i x), A y (U.U (-t) (Band.proj U l z))⟫_ℂ :=
  integrated_inner U i l A ha hb f x z

theorem operator_input (z : E) :
    operator hU i l A ha hb f (Band.proj U l z) = operator hU i l A ha hb f z := by
  apply ext_inner_left ℂ
  intro x
  rw [operator_inner, operator_inner, Band.proj_eq_self (Band.proj_mem U l z)]

theorem operator_output (z : E) :
    Band.proj U i (operator hU i l A ha hb f z) = operator hU i l A ha hb f z := by
  apply ext_inner_left ℂ
  intro x
  rw [← Band.proj_inner, operator_inner, operator_inner, Band.proj_eq_self (Band.proj_mem U i x)]

theorem operator_mem (z : E) : operator hU i l A ha hb f z ∈ Band.space U i :=
  (operator_output hU i l A ha hb f z) ▸ Band.proj_mem U i (operator hU i l A ha hb f z)

theorem operator_bound (N : ℕ) (z : E) :
    ‖operator hU i l A ha hb f z‖ ≤
      decayCost N * testSize N f * K / Schur.gap i l ^ N * ‖Band.proj U l z‖ :=
  integrated_norm hU i l A ha hb f N z

theorem operator_norm (N : ℕ) :
    ‖operator hU i l A ha hb f‖ ≤ decayCost N * testSize N f * K / Schur.gap i l ^ N := by
  have hc := div_nonneg (mul_nonneg (mul_nonneg (decayCost_nonneg N) (testSize_nonneg N f))
    (bound_nonneg hb)) (pow_pos (Schur.gap_pos i l) N).le
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun z =>
    (operator_bound hU i l A ha hb f N z).trans
      (mul_le_mul_of_nonneg_left (Band.norm_proj U l z) hc)

theorem operator_growth (hB : ∀ y, ‖A y‖ ≤ K * Schur.growth i l) (N : ℕ) (z : E) :
    ‖operator hU i l A ha hB f z‖ ≤
      decayCost N * testSize N f * K * Schur.growth i l / Schur.gap i l ^ N *
        ‖Band.proj U l z‖ := by
  rw [mul_assoc _ K (Schur.growth i l)]
  exact operator_bound hU i l A ha hB f N z

theorem operator_proj_input (n : ℕ) (z : E) :
    operator hU i l A ha hb f (Band.proj U n z) =
      if l = n then operator hU i l A ha hb f z else 0 := by
  split
  · subst n
    exact operator_input hU i l A ha hb f z
  · rename_i hn
    rw [← operator_input hU i l A ha hb f (Band.proj U n z),
      Band.proj_of_ne hn (Band.proj_mem U n z), map_zero]

theorem operator_proj_output (n : ℕ) (z : E) :
    Band.proj U n (operator hU i l A ha hb f z) =
      if n = i then operator hU i l A ha hb f z else 0 := by
  split
  · subst n
    exact operator_output hU i l A ha hb f z
  · exact Band.proj_of_ne ‹_› (operator_mem hU i l A ha hb f z)

end StressTensor.IsingIII.RealTime.Oscillation
end
