module

public import StressTensor.IsingIII.RealTime.Oscillation.Spacetime
import UniqueCFT.Conformal.Domain.Conjugate
import Mathlib.Tactic.Positivity

/-! Strong continuity and absolute integrability of the doubly projected
space-time kernel. The operator family need only be strongly continuous.
The vector integral will therefore give genuine matrix elements even
without operator-norm measurability of the family. -/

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

omit [CompleteSpace E] in
theorem strong_apply (A : Place → E →L[ℂ] E)
    (ha : ∀ x, Continuous (fun y => A y x)) (hb : ∀ y, ‖A y‖ ≤ K) :
    Continuous (fun q : Place × E => A q.1 q.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun q => K * ‖q.2 - p.2‖ + ‖A q.1 p.2 - A p.1 p.2‖)
    (fun q => ?_) ?_
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (A q.1 p.2) _).trans (add_le_add ?_ le_rfl)
    rw [← map_sub]
    exact ((A q.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  · have h₁ := ((continuous_snd.tendsto p).sub_const p.2).norm.const_mul K
    have h₂ := (((ha p.2).comp continuous_fst).tendsto p).sub_const (A p.1 p.2)
    simpa using h₁.add h₂.norm

def trajectory (U : OneParameterUnitaryGroup E) (i l : ℕ) (A : Place → E →L[ℂ] E)
    (f : 𝓢(Point 2, ℂ)) (z : E) (q : Place × ℝ) : E :=
  f (Plane.join q.2 q.1) •
    Band.proj U i (U.U q.2 (A q.1 (U.U (-q.2) (Band.proj U l z))))

theorem trajectory_continuous (U : OneParameterUnitaryGroup E) (i l : ℕ)
    (A : Place → E →L[ℂ] E) (ha : ∀ x, Continuous (fun y => A y x))
    (hb : ∀ y, ‖A y‖ ≤ K) (f : 𝓢(Point 2, ℂ)) (z : E) :
    Continuous (trajectory U i l A f z) := by
  have h₁ : Continuous (fun q : Place × ℝ => U.U (-q.2) (Band.proj U l z)) :=
    (U.continuous _).comp continuous_snd.neg
  have h₂ := (strong_apply A ha hb).comp (continuous_fst.prodMk h₁)
  have h₃ := (Domain.orbit_joint U).comp (continuous_snd.prodMk h₂)
  have h₄ := Plane.continuous_join.comp (continuous_snd.prodMk continuous_fst)
  exact (f.continuous.comp h₄).smul ((Band.proj U i).continuous.comp h₃)

theorem trajectory_norm (U : OneParameterUnitaryGroup E) (i l : ℕ)
    (A : Place → E →L[ℂ] E) (hb : ∀ y, ‖A y‖ ≤ K) (f : 𝓢(Point 2, ℂ)) (z : E)
    (q : Place × ℝ) :
    ‖trajectory U i l A f z q‖ ≤ majorant 0 f q.1 q.2 * (K * ‖Band.proj U l z‖) := by
  rw [trajectory, norm_smul]
  refine mul_le_mul (slice_value 0 f q.1 q.2) ((Band.norm_proj _ _ _).trans ?_)
    (norm_nonneg _) (majorant_nonneg _ _ _ _)
  rw [norm_group]
  refine ((A q.1).le_opNorm _).trans ?_
  rw [norm_group]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem trajectory_integrable (U : OneParameterUnitaryGroup E) (i l : ℕ)
    (A : Place → E →L[ℂ] E) (ha : ∀ x, Continuous (fun y => A y x))
    (hb : ∀ y, ‖A y‖ ≤ K) (f : 𝓢(Point 2, ℂ)) (z : E) :
    Integrable (trajectory U i l A f z) (volume.prod volume) :=
  ((integrable_majorant_prod 0 f).mul_const _).mono'
    (trajectory_continuous U i l A ha hb f z).aestronglyMeasurable
      (Eventually.of_forall (trajectory_norm U i l A hb f z))

theorem trajectory_inner (U : OneParameterUnitaryGroup E) (i l : ℕ)
    (A : Place → E →L[ℂ] E) (f : 𝓢(Point 2, ℂ)) (x z : E) (q : Place × ℝ) :
    ⟪x, trajectory U i l A f z q⟫_ℂ =
      f (Plane.join q.2 q.1) *
        ⟪U.U (-q.2) (Band.proj U i x), A q.1 (U.U (-q.2) (Band.proj U l z))⟫_ℂ := by
  rw [trajectory, inner_smul_right, ← Band.proj_inner, Band.time_inner]

theorem matrix_integrable (U : OneParameterUnitaryGroup E) (i l : ℕ)
    (A : Place → E →L[ℂ] E) (ha : ∀ x, Continuous (fun y => A y x))
    (hb : ∀ y, ‖A y‖ ≤ K) (f : 𝓢(Point 2, ℂ)) (x z : E) :
    Integrable (fun q : Place × ℝ => f (Plane.join q.2 q.1) *
      ⟪U.U (-q.2) (Band.proj U i x), A q.1 (U.U (-q.2) (Band.proj U l z))⟫_ℂ)
        (volume.prod volume) := by
  simp_rw [← trajectory_inner]
  exact (trajectory_integrable U i l A ha hb f z).const_inner x

theorem integrated_inner (U : OneParameterUnitaryGroup E) (i l : ℕ)
    (A : Place → E →L[ℂ] E) (ha : ∀ x, Continuous (fun y => A y x))
    (hb : ∀ y, ‖A y‖ ≤ K) (f : 𝓢(Point 2, ℂ)) (x z : E) :
    ⟪x, ∫ q, trajectory U i l A f z q ∂(volume.prod volume)⟫_ℂ =
      ∫ y, ∫ t, f (Plane.join t y) *
        ⟪U.U (-t) (Band.proj U i x), A y (U.U (-t) (Band.proj U l z))⟫_ℂ := by
  rw [← integral_inner (trajectory_integrable U i l A ha hb f z)]
  simp_rw [trajectory_inner]
  exact integral_prod _ (matrix_integrable U i l A ha hb f x z)

end StressTensor.IsingIII.RealTime.Oscillation
end
