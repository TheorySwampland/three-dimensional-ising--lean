module

public import NonzeroQFT.OSClusterProduct
import NonzeroQFT.OSTensorPower
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Uniform approximation by finite sums of compactly supported real external products. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom
open scoped ContDiff

private def smoothProducts (n : ℕ) : Submonoid C(Config 2 n, ℝ) where
  carrier := {p | ∃ f : Fin n → Point 2 → ℝ,
    (∀ i, ContDiff ℝ ∞ (f i)) ∧ ∀ x, p x = ∏ i, f i (x i)}
  one_mem' := ⟨fun _ _ => 1, fun _ => contDiff_const, fun _ => by simp⟩
  mul_mem' := by
    rintro p q ⟨f, hf, hfp⟩ ⟨g, hg, hgq⟩
    refine ⟨fun i y => f i y * g i y, fun i => (hf i).mul (hg i), fun x => ?_⟩
    rw [ContinuousMap.mul_apply, hfp, hgq, Finset.prod_mul_distrib]

private def smoothProductAlgebra (n : ℕ) : Subalgebra ℝ C(Config 2 n, ℝ) :=
  Algebra.adjoin ℝ (smoothProducts n : Set C(Config 2 n, ℝ))

private theorem smoothProductAlgebra_separatesPoints (n : ℕ) :
    (smoothProductAlgebra n).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  let p : C(Config 2 n, ℝ) := ⟨fun z => z i j, by fun_prop⟩
  refine ⟨p, ⟨p, Algebra.subset_adjoin ?_, rfl⟩, hj⟩
  let f : Fin n → Point 2 → ℝ := Function.update (fun _ _ => 1) i (fun u => u j)
  refine ⟨f, fun k => ?_, fun z => ?_⟩
  · by_cases hk : k = i
    · subst k
      simpa [f] using
        (contDiff_apply ℝ (n := ∞) (fun _ : Fin 3 => ℝ) j :
          ContDiff ℝ ∞ (fun u : Point 2 => u j))
    · simpa [f, Function.update_of_ne hk] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Point 2 => (1 : ℝ)))
  · change z i j = ∏ k, f k (z k)
    rw [Finset.prod_eq_single i]
    · simp [f]
    · intro k _ hk
      simp [f, Function.update_of_ne hk]
    · simp

private theorem exists_cutoffRealTensor {n : ℕ} (ψ : RealTest)
    (hψ : HasCompactSupport (ψ : Point 2 → ℝ)) {p : C(Config 2 n, ℝ)}
    (hp : p ∈ smoothProductAlgebra n) :
    ∃ P ∈ RealTensorSpan n, ∀ x, P x = (((∏ i, ψ (x i)) * p x : ℝ) : ℂ) := by
  change p ∈ (smoothProductAlgebra n).toSubmodule at hp
  rw [smoothProductAlgebra, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨f, hf, hfp⟩ := hp
      have ht (i : Fin n) : HasCompactSupport (fun y => ψ y * f i y) :=
        hψ.mul_right (f' := f i)
      let t (i : Fin n) : RealTest := (ht i).toSchwartzMap (ψ.smooth'.mul (hf i))
      obtain ⟨P, hP⟩ := exists_realTensor n t
      refine ⟨P, Submodule.subset_span ⟨t, ht, hP⟩, fun x => ?_⟩
      rw [hP, hfp]
      change (↑(∏ i, ψ (x i) * f i (x i)) : ℂ) = _
      rw [Finset.prod_mul_distrib]
  | zero =>
      exact ⟨0, zero_mem _, fun _ => by simp⟩
  | add p q _ _ hp hq =>
      obtain ⟨P, hP, hP'⟩ := hp
      obtain ⟨Q, hQ, hQ'⟩ := hq
      refine ⟨P + Q, add_mem hP hQ, fun x => ?_⟩
      simp only [add_apply, hP', hQ', ContinuousMap.add_apply, Complex.ofReal_mul]
      simp [mul_add]
  | smul c p hp ih =>
      obtain ⟨P, hP, hP'⟩ := ih
      refine ⟨(c : ℂ) • P, Submodule.smul_mem (RealTensorSpan n) _ hP, fun x => ?_⟩
      simp only [smul_apply, smul_eq_mul, hP', ContinuousMap.smul_apply, Complex.ofReal_mul]
      ring

/-- A compact joint test is uniformly approximable by sums of real external products
with a fixed product envelope for both the test and the approximation error. -/
theorem exists_realTensorSpan_approx {n : ℕ} (F : Test 2 n)
    (hF : HasCompactSupport (F : Config 2 n → ℂ)) :
    ∃ ψ : RealTest, HasCompactSupport (ψ : Point 2 → ℝ) ∧ (∀ x, 0 ≤ ψ x) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖F x‖ ≤ B * ∏ i, ψ (x i)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ P ∈ RealTensorSpan n, ∀ x, ‖F x - P x‖ ≤ ε * ∏ i, ψ (x i) := by
  obtain ⟨r, hr, hrF⟩ := hF.isBounded.exists_pos_norm_le
  let b : ContDiffBump (0 : Point 2) := ⟨r, r + 1, hr, by linarith⟩
  let ψ : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  let weight (x : Config 2 n) := ∏ i, ψ (x i)
  have hψ : HasCompactSupport (ψ : Point 2 → ℝ) := b.hasCompactSupport
  have hψ_nonneg (x : Point 2) : 0 ≤ ψ x := b.nonneg
  have hweight_nonneg (x : Config 2 n) : 0 ≤ weight x :=
    Finset.prod_nonneg fun i _ => hψ_nonneg (x i)
  have hweight_one (x : Config 2 n) (hx : x ∈ tsupport (F : Config 2 n → ℂ)) :
      weight x = 1 := by
    apply Finset.prod_eq_one
    intro i _
    apply b.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (norm_le_pi_norm x i).trans (hrF x hx)
  have hFweight (x : Config 2 n) : F x = (weight x : ℂ) * F x := by
    by_cases hx : x ∈ tsupport (F : Config 2 n → ℂ)
    · rw [hweight_one x hx, Complex.ofReal_one, one_mul]
    · have hzero : F x = 0 := Function.notMem_support.mp
        (fun h => hx (subset_tsupport _ h))
      rw [hzero, mul_zero]
  refine ⟨ψ, hψ, hψ_nonneg, ⟨SchwartzMap.seminorm ℂ 0 0 F, apply_nonneg _ _, ?_⟩, ?_⟩
  · intro x
    change ‖F x‖ ≤ SchwartzMap.seminorm ℂ 0 0 F * weight x
    calc
      ‖F x‖ = weight x * ‖F x‖ := by
        conv_lhs => rw [hFweight x]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hweight_nonneg x)]
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ F x) (hweight_nonneg x)
  · let K := Metric.closedBall (0 : Config 2 n) (r + 1)
    have hK : IsCompact K := isCompact_closedBall _ _
    have houtside (x : Config 2 n) (hx : x ∉ K) : weight x = 0 := by
      have hx' : ¬ ‖x‖ ≤ r + 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
      rw [pi_norm_le_iff_of_nonneg (by positivity)] at hx'
      push Not at hx'
      obtain ⟨i, hi⟩ := hx'
      apply Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
      apply b.zero_of_le_dist
      simpa only [dist_zero_right] using hi.le
    intro ε hε
    let FRe : C(Config 2 n, ℝ) := ⟨fun x => (F x).re, Complex.continuous_re.comp F.continuous⟩
    let FIm : C(Config 2 n, ℝ) := ⟨fun x => (F x).im, Complex.continuous_im.comp F.continuous⟩
    have happrox (f : C(Config 2 n, ℝ)) :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        (smoothProductAlgebra_separatesPoints n) f hK (ε := ε / 2) (by positivity)
    obtain ⟨p, hp, hp'⟩ := happrox FRe
    obtain ⟨q, hq, hq'⟩ := happrox FIm
    obtain ⟨P, hP, hP'⟩ := exists_cutoffRealTensor ψ hψ hp
    obtain ⟨Q, hQ, hQ'⟩ := exists_cutoffRealTensor ψ hψ hq
    refine ⟨P + Complex.I • Q, add_mem hP (Submodule.smul_mem (RealTensorSpan n) _ hQ), fun x => ?_⟩
    change ‖F x - (P + Complex.I • Q) x‖ ≤ ε * weight x
    have hW : F x - (P + Complex.I • Q) x =
        (weight x : ℂ) * (F x - ((p x : ℂ) + Complex.I * (q x : ℂ))) := by
      simp only [add_apply, smul_apply, smul_eq_mul, hP', hQ', Complex.ofReal_mul]
      conv_lhs => rw [hFweight x]
      ring
    rw [hW, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hweight_nonneg x), mul_comm ε]
    by_cases hx : x ∈ K
    · apply mul_le_mul_of_nonneg_left _ (hweight_nonneg x)
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, add_zero, zero_add]
      have hp'' : ‖p x - (F x).re‖ < ε / 2 := hp' x hx
      have hq'' : ‖q x - (F x).im‖ < ε / 2 := hq' x hx
      rw [Real.norm_eq_abs, abs_sub_comm] at hp'' hq''
      linarith
    · rw [houtside x hx, zero_mul, zero_mul]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
