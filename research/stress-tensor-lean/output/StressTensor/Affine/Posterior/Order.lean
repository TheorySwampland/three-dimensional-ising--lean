module

public import StressTensor.Affine.Posterior.Main

/-! Positive and negative moments at distinct prescribed orders under
the same reference. Smaller patches are allowed at the original cutoff. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter ProbabilityTheory
open UniqueCFT.Overlap UniqueCFT.Observation UniqueCFT.Observation.Mixture Amplified

def MaskOrder (ν : CriticalState) (d p q δ K : ℝ) : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ (D : Finset Site) (b : Site → ℝ),
    (∀ i, b i ^ 2 ≤ d / varianceScale ν s) →
    ∀ l : ℝ, 0 < l → l ≤ δ → 1 ≤ l * s → ∀ (x : Site) (T : Finset ↥D),
    let B := Norm.patch D s l x
    let ρ := (Norm.outerLaw ν D b B T).prod (stdGaussian (Space D))
    let Q := conditionalDensity
      (posterior (prior ν D) (fun ω => select B 0 (select T (signal D b ω) 0)))
      (fun ω => select B (select T (signal D b ω) 0) 0)
    let P := conditionalDensity (Norm.outerPrior ν D b B) (Norm.innerSignal D b B)
    RpowBound ρ Q p K ∧ RpowBound ρ P (-q) K

theorem mask_order (ν : CriticalState) {d p q : ℝ} (hd : 0 < d) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ K ∧ MaskOrder ν d p q δ K := by
  obtain ⟨c, K, hc, hK, h⟩ := moments ν hd one_pos hp
  obtain ⟨c', K', hc', _, h'⟩ := moments ν hd one_pos hq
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

theorem mask_sixteen (ν : CriticalState) {d : ℝ} (hd : 0 < d) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ K ∧ MaskOrder ν d 4 16 δ K :=
  mask_order ν hd (by norm_num) (by norm_num)

end StressTensor.Affine.Posterior
end
