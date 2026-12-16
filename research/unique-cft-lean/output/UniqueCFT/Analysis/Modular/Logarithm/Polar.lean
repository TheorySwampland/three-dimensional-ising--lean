module

public import UniqueCFT.Analysis.Modular.Logarithm.Resolver
public import UniqueCFT.Analysis.Modular.Polar
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! The second component of the weighted graph projection determines
the modular conjugate of the tested vector. Only agreement along a
set accumulating at one is needed. The two Hilbert spaces can be
different and so can the ambient identifications. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open Filter MeasureTheory Set ClosedSubmodule
open scoped Topology ContinuousFunctionalCalculus

variable {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : StandardSubspace E} {T : StandardSubspace F} {x : E} {y : F}
    {i : E →L[ℝ] H} {j : F →L[ℝ] H}

private def Match (S : StandardSubspace E) (T : StandardSubspace F)
    (i : E →L[ℝ] H) (j : F →L[ℝ] H) (x : E) (y : F) : Prop :=
  ∀ n : ℕ, i (flip S ((transform S ^ n) x)) = j (flip T ((transform T ^ n) y))

private theorem match_of_resolver
    (he : ∃ᶠ t : ℝ in 𝓝[>] 1,
      i (flip S (resolver S t x)) = j (flip T (resolver T t y))) : Match S T i j x y := by
  intro n
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
    exact tendsto_nhds_unique_of_frequently_eq
      ((i.continuous.comp (flip S).continuous).continuousAt.tendsto.comp (resolver_tendsto S x))
      ((j.continuous.comp (flip T).continuous).continuousAt.tendsto.comp (resolver_tendsto T y)) he
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
    have he₀ : i (flip S x) = j (flip T y) := tendsto_nhds_unique_of_frequently_eq
      ((i.continuous.comp (flip S).continuous).continuousAt.tendsto.comp (resolver_tendsto S x))
      ((j.continuous.comp (flip T).continuous).continuousAt.tendsto.comp (resolver_tendsto T y)) he
    apply ih
    refine (he.and_eventually self_mem_nhdsWithin).mono ?_
    rintro t ⟨h,ht⟩
    change 1 < t at ht
    rw [resolver_step S x (one_pos.trans ht), resolver_step T y (one_pos.trans ht),
      map_add, map_smul, map_add, map_smul, map_add, map_smul, map_add, map_smul, he₀] at h
    exact smul_right_injective H (sub_ne_zero.mpr ht.ne) (add_left_cancel h)

private abbrev calcOn (S : StandardSubspace E) :=
  cfcHomSuperset (transform_selfAdjoint S) (spectrum_transform S)

private theorem match_interval (f : C(Axis, ℝ)) :
    ∀ x y, Match S T i j x y → Match S T i j (calcOn S f x) (calcOn T f y) := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro x y h n
    change i (flip S ((transform S ^ n) (calcOn S (algebraMap ℝ _ r) x))) =
      j (flip T ((transform T ^ n) (calcOn T (algebraMap ℝ _ r) y)))
    rw [AlgHomClass.commutes, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, smul_apply, one_apply_eq_self, ← Complex.coe_smul, ← Complex.coe_smul r y,
      map_smul (transform S ^ n), map_smul (transform T ^ n), Complex.coe_smul, Complex.coe_smul,
      map_smul, map_smul, map_smul, map_smul, h n]
  | id =>
    intro x y h n
    unfold calcOn
    rw [cfcHomSuperset_id, cfcHomSuperset_id, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← pow_succ, ← pow_succ, h (n+1)]
  | star_id =>
    intro x y h n
    unfold calcOn
    rw [map_star, map_star, cfcHomSuperset_id, cfcHomSuperset_id,
      (transform_selfAdjoint S).star_eq, (transform_selfAdjoint T).star_eq,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ, h (n+1)]
  | add f g hf hg =>
    intro x y h n
    rw [map_add, map_add, add_apply, add_apply, map_add, map_add, map_add, map_add,
      map_add, map_add, hf x y h n, hg x y h n]
  | mul f g hf hg =>
    intro x y h
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    exact hf _ _ (hg x y h)
  | frequently f hf =>
    intro x y h n
    have hc (U : StandardSubspace E) : Continuous (calcOn U) := cfcHomSuperset_continuous _ _
    have hd (U : StandardSubspace F) : Continuous (calcOn U) := cfcHomSuperset_continuous _ _
    have h₁ := (i.continuous.comp (flip S).continuous).comp
      ((transform S ^ n).continuous.comp ((hc S).clm_apply (continuous_const (y := x))))
    have h₂ := (j.continuous.comp (flip T).continuous).comp
      ((transform T ^ n).continuous.comp ((hd T).clm_apply (continuous_const (y := y))))
    by_contra hne
    apply hf
    filter_upwards [(h₁.sub h₂).continuousAt.eventually_ne (sub_ne_zero.mpr hne)] with g hg
    exact fun hh => hg (sub_eq_zero.mpr (hh x y h n))

private def ratio (n : ℕ) (s : ℝ) : ℝ :=
  middle n s / Real.sqrt (max (threshold n) s * max (threshold n) (1 - s))

private theorem ratio_continuous (n : ℕ) : Continuous (ratio n) := by
  refine (middle_continuous n).div (by fun_prop) (fun s => ?_)
  exact (Real.sqrt_pos.2 (mul_pos (lt_max_of_lt_left (threshold_pos n))
    (lt_max_of_lt_left (threshold_pos n)))).ne'

private theorem ratio_low (S : StandardSubspace E) (x : E) (n : ℕ) :
    flip S (cfc (ratio n) (transform S) x) = polar S (low S n x) := by
  rw [← polar_modulus, ← mul_apply_eq_comp, modulus, low,
    ← cfc_mul _ _ _ (by fun_prop) (ratio_continuous n).continuousOn]
  congr 2
  apply cfc_congr
  intro s _
  change Real.sqrt (s * (1 - s)) * ratio n s = middle n s
  by_cases h : middle n s = 0
  · simp only [ratio, h, zero_div, mul_zero]
  obtain ⟨hs,ht⟩ := middle_support h
  rw [ratio, max_eq_right hs.le, max_eq_right ht.le,
    mul_div_cancel₀ _ (Real.sqrt_pos.2 (mul_pos ((threshold_pos n).trans hs)
      ((threshold_pos n).trans ht))).ne']

theorem polar_eq_of_frequently_resolver
    (he : ∃ᶠ t : ℝ in 𝓝[>] 1,
      i (flip S (resolver S t x)) = j (flip T (resolver T t y))) :
    i (polar S x) = j (polar T y) := by
  have ha (n : ℕ) : i (polar S (low S n x)) = j (polar T (low T n y)) := by
    rw [← ratio_low, ← ratio_low,
      cfc_apply _ _ (transform_selfAdjoint S) (ratio_continuous n).continuousOn,
      cfc_apply _ _ (transform_selfAdjoint T) (ratio_continuous n).continuousOn]
    have h := match_interval ⟨fun s => ratio n s.val,
      (ratio_continuous n).comp continuous_subtypeVal⟩ x y (match_of_resolver he) 0
    rwa [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self] at h
  exact tendsto_nhds_unique
    (((i.continuous.comp (polar S).continuous).continuousAt.tendsto.comp
      (low_tendsto S x)).congr ha)
    ((j.continuous.comp (polar T).continuous).continuousAt.tendsto.comp (low_tendsto T y))

end UniqueCFT.Modular.Logarithm
end
