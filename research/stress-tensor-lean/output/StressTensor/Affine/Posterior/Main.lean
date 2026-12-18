module

public import StressTensor.Affine.Posterior.Limit
public import StressTensor.Affine.Posterior.Mask

/-! Uniform two-sided conditional moments in the infinite critical state.
The test report can include any part of the nominal exterior. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter ProbabilityTheory
open UniqueCFT.Overlap UniqueCFT.Observation UniqueCFT.Observation.Mixture Amplified

/-- Arbitrary positive order and its negative, for two unrelated
amplitude arrays on the original critical marginal. -/
theorem moments (ν : CriticalState) {d L p : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hp : 1 ≤ p) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ᶠ s : ℕ in atTop, ∀ k : ℝ, 1 ≤ k → k ≤ s →
      ∀ (D : Finset Site) (a b w : Site → ℝ) (x : Site),
      (∀ i, a i ^ 2 ≤ d / varianceScale ν s) →
      (∀ i, b i ^ 2 ≤ d / varianceScale ν s) →
      (∀ i, w i ^ 2 ≤ c / varianceScale ν k) →
      (∀ i, w i ≠ 0 → (latticeRadius (i - x) : ℝ) ≤ L * k) →
      let ρ := (Local.reportLaw (prior ν D) (signal D a)).prod (stdGaussian (Space D))
      RpowBound ρ (conditional ν D b w) p K ∧
        RpowBound ρ (conditional ν D b w) (-p) K := by
  obtain ⟨c, K, hc, hK, h⟩ := finite_moments ν hd hL hp
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [h] with s hs
  intro k hk hks D a b w x ha hb hw hx
  have h' := hs k hk hks D a b w x ha hb hw hx
  exact ⟨transfer ν D a b w (zero_le_one.trans hK) (fun n => (h' n).1),
    transfer ν D a b w (zero_le_one.trans hK) (fun n => (h' n).2)⟩

theorem small_dose (ν : CriticalState) {d L : ℝ} (hd : 0 < d) (hL : 0 < L) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ SmallDose ν d L c K := by
  obtain ⟨c, K, hc, hK, h⟩ := moments ν hd hL (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [h] with s hs
  intro D b hb B T k hk hks x w hw hx
  simp only [Norm.outerLaw, Norm.outerPrior, select_signal, complement_signal]
  exact (hs k hk hks D (mask Bᶜ (mask T b)) (mask Bᶜ b) w x
    (mask_le _ _ (mask_le _ _ hb)) (mask_le _ _ hb) hw hx).1

/-- In a sufficiently small patch the true conditional fourth moment
and the inverse model eighth moment are bounded under the same law. -/
theorem mask_moments (ν : CriticalState) {d : ℝ} (hd : 0 < d) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ K ∧ MaskMoments ν d δ K := by
  obtain ⟨c, K, hc, hK, h⟩ := moments ν hd one_pos (by norm_num : (1 : ℝ) ≤ 4)
  obtain ⟨c', K', hc', _, h'⟩ := moments ν hd one_pos (by norm_num : (1 : ℝ) ≤ 8)
  obtain ⟨θ, hθ, hsmall⟩ := small_relative_weight ν hd (lt_min hc hc')
  refine ⟨min θ 1, max K K', lt_min hθ one_pos, min_le_right _ _, le_max_of_le_left hK, ?_⟩
  filter_upwards [h, h'] with s hs hs'
  intro D b hb l _ hl hmin x T
  let B := Norm.patch D s l x
  have hls := mul_le_of_le_one_left (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    (hl.trans (min_le_right _ _))
  have hloc := hsmall (l * s) s hmin (mul_le_mul_of_nonneg_right
    (hl.trans (min_le_left _ _)) (Nat.cast_nonneg _))
  have hv := (varianceScale_pos ν (zero_lt_one.trans_le hmin)).le
  have hfull := mask_le Bᶜ b hb
  have htrue := mask_le Bᶜ _ (mask_le T b hb)
  have htest (i : Site) := (hb i).trans hloc
  have hq := hs (l * s) hmin hls D (mask Bᶜ (mask T b)) (mask Bᶜ (mask T b))
    (mask B (mask T b)) x htrue htrue
    (mask_le B _ (mask_le T b (fun i => (htest i).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) hv))))
    (patch_support _ s l x)
  have hp := hs' (l * s) hmin hls D (mask Bᶜ (mask T b)) (mask Bᶜ b)
    (mask B b) x htrue hfull
    (mask_le B b (fun i => (htest i).trans
      (div_le_div_of_nonneg_right (min_le_right _ _) hv)))
    (patch_support _ s l x)
  have he (U : Finset ↥D) : Norm.innerSignal D b U = signal D (mask U b) :=
    funext (select_signal U b)
  simp only [Norm.outerLaw, Norm.outerPrior, he, select_signal, complement_signal]
  exact ⟨hq.1.mono (le_max_left _ _), hp.2.mono (le_max_right _ _)⟩

end StressTensor.Affine.Posterior
end
