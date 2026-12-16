module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Convergence of dilations in the topology of uniform convergence on bounded
sets of real Schwartz tests. -/

@[expose] public section
noncomputable section
namespace IsingI

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.Foundation Filter
open scoped Topology

private theorem le_norm_dilation {t : ℝ} (ht : 1 ≤ t) (x : Point 2) : ‖x‖ ≤ ‖t • x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)]
  exact le_mul_of_one_le_left (norm_nonneg _) ht

/-- Differentiate on the radial segment from x to r x. The extra weight
on the next derivative absorbs the speed of this parametrization. -/
private theorem radial_difference (f : RealTest) (x : Point 2) (k n : ℕ)
    {r : ℝ} (hr : 1 ≤ r) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (r • x) - iteratedFDeriv ℝ n f x‖ ≤
      SchwartzMap.seminorm ℝ (k + 1) (n + 1) f * (r - 1) := by
  let D := iteratedFDeriv ℝ n f
  let g (t : ℝ) := ‖x‖ ^ k • D (t • x)
  let g' (t : ℝ) := ‖x‖ ^ k • fderiv ℝ D (t • x) x
  have hd (t : ℝ) : HasDerivAt g (g' t) t := by
    have hD : DifferentiableAt ℝ D (t • x) :=
      (f.smooth (n + 1)).contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast n.lt_succ_self)
    have hx : HasDerivAt (fun u : ℝ => u • x) x t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
    exact (hD.hasFDerivAt.comp_hasDerivAt t hx).const_smul (‖x‖ ^ k)
  have hb (t : ℝ) (ht : t ∈ Set.Ico 1 r) :
      ‖g' t‖ ≤ SchwartzMap.seminorm ℝ (k + 1) (n + 1) f := by
    rw [show g' t = ‖x‖ ^ k • fderiv ℝ D (t • x) x from rfl, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ‖x‖ ^ k * (‖fderiv ℝ D (t • x)‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n + 1) f (t • x)‖ := by
        rw [show ‖fderiv ℝ D (t • x)‖ = _ from norm_fderiv_iteratedFDeriv, pow_succ]
        ring
      _ ≤ ‖t • x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n + 1) f (t • x)‖ := by
        gcongr
        exact le_norm_dilation ht.1 x
      _ ≤ _ := SchwartzMap.le_seminorm ℝ _ _ f _
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hd t).hasDerivWithinAt) hb r (Set.right_mem_Icc.mpr hr)
  simpa only [g, D, one_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg
    (norm_nonneg x) k)] using h

/-- A dilation by r ≥ 1 changes each Schwartz seminorm by at most two error
terms, both vanishing as r approaches one. -/
theorem seminorm_dilateTest_sub_le (f : RealTest) (k n : ℕ) {r : ℝ}
    (hr : 0 < r) (hle : 1 ≤ r) :
    SchwartzMap.seminorm ℝ k n (dilateTest r hr f - f) ≤
      SchwartzMap.seminorm ℝ k n f * ‖r ^ n - 1‖ +
      SchwartzMap.seminorm ℝ (k + 1) (n + 1) f * (r - 1) := by
  have hpos := sub_nonneg.mpr hle
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity)
  intro x
  have hsub : ⇑(dilateTest r hr f - f) = fun y => f (r • y) - f y := rfl
  have hd : ContDiff ℝ n (fun y => f (r • y)) := (dilateTest r hr f).smooth n
  have hf : ContDiff ℝ n f := f.smooth n
  rw [hsub, fun_iteratedFDeriv_sub_apply hd.contDiffAt hf.contDiffAt,
    iteratedFDeriv_comp_const_smul r hf]
  let D := iteratedFDeriv ℝ n f
  have hsplit : r ^ n • D (r • x) - D x =
      (r ^ n - 1) • D (r • x) + (D (r • x) - D x) := by
    rw [sub_smul, one_smul, sub_add_sub_cancel]
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (norm_nonneg x) k)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (radial_difference f x k n hle)
  rw [norm_smul, mul_left_comm, mul_comm ‖r ^ n - 1‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine le_trans ?_ (SchwartzMap.le_seminorm ℝ k n f (r • x))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (le_norm_dilation hle x) k) (norm_nonneg _)

/-- Dilations tending to one from above converge to the identity uniformly
on every bounded subset of the real Schwartz space. -/
theorem tendsto_dilateTest {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hle : ∀ j, 1 ≤ r j) (ht : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun j => dilateTest (r j) (hr j)) atTop
      (𝓝 (ContinuousLinearMap.id ℝ RealTest)) := by
  let I := ContinuousLinearMap.id ℝ RealTest
  have hs := schwartz_withSeminorms ℝ (Point 2) ℝ
  have hsub : Tendsto (fun j => dilateTest (r j) (hr j) - I) atTop (𝓝 0) := by
    refine (ContinuousLinearMap.hasBasis_nhds_zero_of_basis hs.hasBasis_zero_ball).tendsto_right_iff.mpr ?_
    rintro ⟨S, s, ε⟩ ⟨hS, hε⟩
    have hb := hs.isVonNBounded_iff_seminorm_bounded.mp hS
    have hsmall : ∀ᶠ j in atTop, ∀ m ∈ s, ∀ f ∈ S,
        schwartzSeminormFamily ℝ (Point 2) ℝ m (dilateTest (r j) (hr j) f - f) < ε := by
      apply (eventually_all_finset s).mpr
      rintro ⟨k, n⟩ _
      obtain ⟨A, _, ha⟩ := hb (k, n)
      obtain ⟨B, _, hb'⟩ := hb (k + 1, n + 1)
      have ht' : Tendsto (fun j => A * ‖r j ^ n - 1‖ + B * (r j - 1)) atTop (𝓝 0) := by
        simpa only [one_pow, sub_self, norm_zero, mul_zero, add_zero] using
          ((((ht.pow n).sub_const 1).norm.const_mul A).add ((ht.sub_const 1).const_mul B))
      filter_upwards [ht'.eventually_lt_const hε] with j hj f hf
      refine lt_of_le_of_lt ((seminorm_dilateTest_sub_le f k n (hr j) (hle j)).trans ?_) hj
      exact add_le_add (mul_le_mul_of_nonneg_right (ha f hf).le (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hb' f hf).le (sub_nonneg.mpr (hle j)))
    filter_upwards [hsmall] with j hj f hf
    apply (Seminorm.mem_ball_zero _).mpr
    exact Seminorm.finset_sup_apply_lt hε fun m hm => hj m hm f hf
  simpa only [sub_add_cancel, zero_add] using hsub.add_const I

end IsingI
end
