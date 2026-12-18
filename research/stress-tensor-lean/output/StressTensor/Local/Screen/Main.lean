module

public import StressTensor.Local.Screen.Decay
import Mathlib.Tactic.Ring

/-! Simultaneous relative error under the true report distribution.
The chosen residual works for every interior and exterior support and
even when the data were sampled using another dose profile. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory UniqueCFT.Observation UniqueCFT.Overlap

private theorem scale_l2 {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℝ} {x L C N : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) (hC : 0 < C)
    (hg : Measurable g) (hb : ∀ y, 0 ≤ g y ∧ g y ≤ L)
    (hm : (∫ y, g y ∂μ) ≤ C * x^(-(2 * N))) :
    L2Bound μ (fun y => Real.exp L * g y)
      (Real.exp L * Real.sqrt ((1 + L) * C) * x^(-N)) := by
  have hK := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one hL) hC
  have h1 : MemLp g 2 μ := MemLp.of_bound hg.aestronglyMeasurable L (.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb y).1]
    exact (hb y).2)
  have h2 : MemLp (fun y => Real.exp L * g y) 2 μ := h1.const_smul (Real.exp L)
  have he : x^(-(2 * N)) = (x^(-N))^2 := by
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    push_cast
    ring
  have hc := (Real.exp_pos L).le
  have ht := (Real.rpow_nonneg hx (-N))
  refine L2Bound.of_integral_le h2 (mul_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)) ht) ?_
  have h3 : (∫ y, (Real.exp L * g y)^2 ∂μ) ≤
      (Real.exp L)^2 * (1 + L) * (∫ y, g y ∂μ) := by
    rw [← integral_const_mul]
    refine integral_mono h2.integrable_sq
      ((h1.integrable (by norm_num)).const_mul _) fun y => ?_
    rw [mul_pow, mul_assoc, sq (g y)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((hb y).2.trans (le_add_of_nonneg_left zero_le_one)) (hb y).1) (sq_nonneg _)
  refine h3.trans ((mul_le_mul_of_nonneg_left hm
    (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one hL))).trans_eq ?_)
  rw [he, mul_pow (Real.exp L * _), mul_pow, Real.sq_sqrt hK.le]
  ring

/-- Mismatched version. The same constant and measurable residual control the
posterior tests for all choices of data-generating amplitudes under the upper
dose bound. No lower dose is imposed on the data-generating array. -/
theorem exists_screened_mismatch (ν : CriticalState) (k : ℕ) (hk : 0 < k) {c A A' N : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hA' : 0 < A') (hN : 0 ≤ N) :
    ∃ (n : ℕ) (C L : ℝ), 1 ≤ n ∧ 0 < C ∧ 0 ≤ L ∧
    ∀ (D : Finset Site) (b : Site → ℝ) (o : Site) (r R d : ℕ) (ℓ : ℝ),
      (n : ℝ) ≤ ℓ → n ≤ d → r + 4 * d ≤ R → R ≤ k * d →
      (∀ i ∈ D, varianceScale ν ℓ * (b i)^2 ≤ A) →
      (∀ i : Site, r + d ≤ latticeRadius (i - o) → latticeRadius (i - o) + d ≤ R →
        (∀ j, i j % 2 = 0) → i ∈ D ∧ c ≤ varianceScale ν ℓ * (b i)^2) →
      let e := fun y => Real.exp L * residual D b o r R y
      Measurable e ∧ (∀ y, 0 ≤ e y ∧ e y ≤ Real.exp L * L) ∧
      (∀ b' : Site → ℝ, (∀ i ∈ D, varianceScale ν ℓ * (b' i)^2 ≤ A') →
        L2Bound (reportLaw (Affine.prior ν D) (Affine.signal D b')) e
          (C * ((R : ℝ) / ℓ)^(-N))) ∧
      ∀ I T : Finset Site, (∀ x ∈ I, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, R ≤ latticeRadius (x - o)) → RelativeBound ν D b I T e := by
  obtain ⟨n, C, L, hn, hC, hL, hm⟩ := exists_mean_decay ν k hk hc hA hA'
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN)
  have hK := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one hL) hC
  refine ⟨n, Real.exp L * Real.sqrt ((1 + L) * C), L, hn,
    mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hK), hL, ?_⟩
  intro D b o r R d ℓ hℓ hd hr hR hb hs
  obtain ⟨hl, ht⟩ := hm D b o r R d ℓ hℓ hd hr hR hb hs
  have hr' : r < R := by omega
  have hg := measurable_residual D b o r R
  have hres := residual_bounds D b hr' hl
  have he := (Real.exp_pos L).le
  refine ⟨measurable_const.mul hg,
    fun y => ⟨mul_nonneg he (hres y).1, mul_le_mul_of_nonneg_left (hres y).2 he⟩,
    ?_, fun _ _ hI hT => relative_bound D b ν hr' hl hI hT⟩
  intro b' hb'
  let _ := probability_report (Affine.prior ν D) (Affine.signal D b')
    (Affine.prior_nonneg ν D) (Affine.prior_total ν D)
  exact scale_l2 (div_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg n).trans hℓ))
    hL hC hg hres (ht b' hb')

/-- For an actual critical-state report, any prescribed order of decay is
available and its constants are uniform over all the finite spin tests. -/
theorem exists_screened (ν : CriticalState) (k : ℕ) (hk : 0 < k) {c A N : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hN : 0 ≤ N) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 < C ∧
    ∀ (D : Finset Site) (b : Site → ℝ) (o : Site) (r R d : ℕ) (ℓ : ℝ),
      (n : ℝ) ≤ ℓ → n ≤ d → r + 4 * d ≤ R → R ≤ k * d →
      (∀ i ∈ D, varianceScale ν ℓ * (b i)^2 ≤ A) →
      (∀ i : Site, r + d ≤ latticeRadius (i - o) → latticeRadius (i - o) + d ≤ R →
        (∀ j, i j % 2 = 0) → i ∈ D ∧ c ≤ varianceScale ν ℓ * (b i)^2) →
      ∀ I T : Finset Site, (∀ x ∈ I, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, R ≤ latticeRadius (x - o)) →
        Screened ν D b I T (C * ((R : ℝ) / ℓ)^(-N)) := by
  obtain ⟨n, C, L, hn, hC, _, hm⟩ := exists_screened_mismatch ν k hk hc hA hA hN
  refine ⟨n, C, hn, hC, ?_⟩
  intro D b o r R d ℓ hℓ hd hr hR hb hs I T hI hT
  obtain ⟨_, he, ht, h⟩ := hm D b o r R d ℓ hℓ hd hr hR hb hs
  exact ⟨fun y => Real.exp L * residual D b o r R y, fun y => (he y).1, ht b hb, h I T hI hT⟩

end StressTensor.Local.Screen
end
