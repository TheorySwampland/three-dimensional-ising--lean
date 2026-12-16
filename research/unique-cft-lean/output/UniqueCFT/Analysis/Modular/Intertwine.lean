module

public import UniqueCFT.Analysis.Modular.Flow
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Real-linear intertwining for the bounded transform and the modular
unitaries. The use of real-linear intertwiners also covers the conjugate
linear block of the Tomita graph projection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex Filter
open scoped Topology ContinuousFunctionalCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private abbrev calcOn (S : StandardSubspace E) :=
  cfcHomSuperset (transform_selfAdjoint S) (spectrum_transform S)

section

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {S : StandardSubspace E} {T : StandardSubspace D} {B : E →L[ℝ] D}

private theorem intertwine_interval
    (h : ∀ x, B (transform S x) = transform T (B x)) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∀ x, B (calcOn S f x) = calcOn T f (B x) := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro x
    change B (calcOn S (algebraMap ℝ _ r) x) = calcOn T (algebraMap ℝ _ r) (B x)
    rw [AlgHomClass.commutes, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, smul_apply, one_apply_eq_self, map_smul]
  | id =>
    unfold calcOn
    rw [cfcHomSuperset_id, cfcHomSuperset_id]
    exact h
  | star_id =>
    unfold calcOn
    rw [map_star, map_star, cfcHomSuperset_id, cfcHomSuperset_id,
      (transform_selfAdjoint S).star_eq, (transform_selfAdjoint T).star_eq]
    exact h
  | add f g hf hg =>
    intro x
    rw [map_add, map_add, add_apply, add_apply, map_add, hf, hg]
  | mul f g hf hg =>
    intro x
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hf, hg]
  | frequently f hf =>
    intro x
    have hc (U : StandardSubspace E) : Continuous (calcOn U) := cfcHomSuperset_continuous _ _
    have hd (U : StandardSubspace D) : Continuous (calcOn U) := cfcHomSuperset_continuous _ _
    have h₁ := B.continuous.comp ((hc S).clm_apply (continuous_const (y := x)))
    have h₂ := (hd T).clm_apply (continuous_const (y := B x))
    by_contra hne
    apply hf
    filter_upwards [(h₁.sub h₂).continuousAt.eventually_ne (sub_ne_zero.mpr hne)] with g hg
    exact fun hh => hg (sub_eq_zero.mpr (hh x))

/-- A real-linear intertwiner of transforms intertwines real continuous
functions of them. -/
theorem intertwine_cfc_between (h : ∀ x, B (transform S x) = transform T (B x))
    {f : ℝ → ℝ} (hf : Continuous f) (x : E) :
    B (cfc f (transform S) x) = cfc f (transform T) (B x) := by
  rw [cfc_apply f _ (transform_selfAdjoint S) hf.continuousOn,
    cfc_apply f _ (transform_selfAdjoint T) hf.continuousOn]
  exact intertwine_interval h ⟨fun s => f s.val, hf.comp continuous_subtypeVal⟩ x

end

variable {S T : StandardSubspace E} {B : E →L[ℝ] E}

theorem intertwine_cfc (h : ∀ x, B (transform S x) = transform T (B x))
    {f : ℝ → ℝ} (hf : Continuous f) (x : E) :
    B (cfc f (transform S) x) = cfc f (transform T) (B x) :=
  intertwine_cfc_between h hf x

private def restrictReal : (E →L[ℂ] E) →+* (E →L[ℝ] E) where
  toFun A := A.restrictScalars ℝ
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem restrict_exp (A : E →L[ℂ] E) :
    restrictReal (NormedSpace.exp A) = NormedSpace.exp (restrictReal A) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  exact NormedSpace.map_exp restrictReal
    (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous A

theorem intertwine_approx (h : ∀ n x, B (I • generator S n x) = I • generator T n (B x))
    (n : ℕ) (t : ℝ) (x : E) : B (approx S n t x) = approx T n t (B x) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have he : SemiconjBy B (restrictReal (t • (I • generator S n)))
      (restrictReal (t • (I • generator T n))) := by
    apply ContinuousLinearMap.ext
    intro y
    change B (t • (I • generator S n y)) = t • (I • generator T n (B y))
    rw [map_smul, h]
  have hv := he.exp_right
  rw [← restrict_exp, ← restrict_exp] at hv
  exact DFunLike.congr_fun hv x

theorem intertwine_motion (h : ∀ n x, B (I • generator S n x) = I • generator T n (B x))
    (t : ℝ) (x : E) : B (motion S t x) = motion T t (B x) :=
  tendsto_nhds_unique
    (((B.continuous.tendsto _).comp (tendsto_orbit S t x)).congr
      fun n => intertwine_approx h n t x) (tendsto_orbit T t (B x))

end UniqueCFT.Modular
end
