module

public import NonzeroQFT.SpectralWedgeGlue
public import NonzeroQFT.SpectralWedgePlancherel
public import NonzeroQFT.SpectralWedgeShiftedLine

/-! Joint logarithmic continuation from four one-coordinate Fourier shifts, as in
§3.3 of the rotation audit. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT.SpectralWedge

open Complex MeasureTheory Set

/-- Two individually holomorphic logarithmic branches with a common continuous real
trace and uniform Gaussian domination on the coordinate shifts yield a joint holomorphic
extension to every narrower logarithmic diamond. The complex variable of the second
branch parametrizes the second coordinate. -/
theorem exists_logDiamond_of_gaussian_branches {α β K : ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < Real.pi / 2)
    {G₁ G₂ : ℂ → ℝ → ℂ} {f : ℝ × ℝ → ℂ}
    (hcont : Continuous f)
    (hreal₁ : ∀ x y : ℝ, G₁ x y = f (x, y))
    (hreal₂ : ∀ x y : ℝ, G₂ y x = f (x, y))
    (hd₁ : ∀ y, DifferentiableOn ℂ (fun z => G₁ z y) {z | |z.im| < Real.pi / 2})
    (hd₂ : ∀ y, DifferentiableOn ℂ (fun z => G₂ z y) {z | |z.im| < Real.pi / 2})
    (hb₁ : ∀ x y t : ℝ, |t| ≤ α →
      ‖G₁ (x + t * I) y‖ ≤ K * spectralWedgeGaussian (x, y))
    (hb₂ : ∀ x y t : ℝ, |t| ≤ α →
      ‖G₂ (x + t * I) y‖ ≤ K * spectralWedgeGaussian (x, y)) :
    ∃ F : ℂ × ℂ → ℂ, DifferentiableOn ℂ F (logDiamond β) ∧
      ∀ x y : ℝ, F (x, y) = f (x, y) := by
  have hαpos : 0 < α := hβ.trans hβα
  have hbase₁ : (fun p : ℝ × ℝ => G₁ p.1 p.2) = f := by
    funext p
    simpa only [Prod.mk.eta] using hreal₁ p.1 p.2
  have hbase₂ : (fun p : ℝ × ℝ => G₂ p.2 p.1) = f := by
    funext p
    simpa only [Prod.mk.eta] using hreal₂ p.1 p.2
  have hf : Integrable f :=
    (integrable_memLp_of_spectralWedgeGaussian_bound hcont.aestronglyMeasurable fun p => by
      simpa only [ofReal_zero, zero_mul, add_zero, hreal₁, Prod.mk.eta] using
        hb₁ p.1 p.2 0 (by simpa using hαpos.le)).1
  have hstrip : {z : ℂ | |z.im| ≤ α} ⊆ {z : ℂ | |z.im| < Real.pi / 2} :=
    fun _ hz => lt_of_le_of_lt hz hα
  have hm₁ : AEStronglyMeasurable (fun p : ℝ × ℝ => G₁ p.1 p.2) volume :=
    hbase₁ ▸ hcont.aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable (fun p : ℝ × ℝ => G₂ p.1 p.2) volume := by
    have he : (fun p : ℝ × ℝ => G₂ p.1 p.2) = f ∘ Prod.swap :=
      funext fun p => hreal₂ p.2 p.1
    rw [he]
    exact (hcont.comp continuous_swap).aestronglyMeasurable
  have hpos : |β| < α := (abs_of_pos hβ).trans_lt hβα
  have hneg : |-β| < α := (abs_neg β).trans_lt hpos
  have hshift₁ {s : ℝ} (hs : |s| < α) :=
    gaussian_shift_fst hs hm₁ (fun y => (hd₁ y).mono hstrip) hb₁
  have hshift₂ {s : ℝ} (hs : |s| < α) :=
    gaussian_shift_snd hs hm₂ (fun y => (hd₂ y).mono hstrip) hb₂
  obtain ⟨hf₁, hL₁, he₁⟩ := hshift₁ hneg
  obtain ⟨hf₂, hL₂, he₂⟩ := hshift₁ hpos
  obtain ⟨hf₃, hL₃, he₃⟩ := hshift₂ hneg
  obtain ⟨hf₄, hL₄, he₄⟩ := hshift₂ hpos
  have h₂ := spectralWedgeL2_of_fourier_shifts hf
    ⟨hf₁, hL₁⟩ ⟨hf₂, hL₂⟩ ⟨hf₃, hL₃⟩ ⟨hf₄, hL₄⟩
    (fun p => by simpa only [hbase₁, neg_mul_neg] using he₁ p)
    (fun p => by simpa only [hbase₁, neg_mul, mul_neg] using he₂ p)
    (fun p => by simpa only [hbase₂, neg_mul_neg] using he₃ p)
    (fun p => by simpa only [hbase₂, neg_mul, mul_neg] using he₄ p)
  have hmeas : AEStronglyMeasurable (spectralPlaneFourier f) volume :=
    (continuous_spectralPlaneFourier hf).aestronglyMeasurable
  have hFourier := integrable_of_spectralWedgeL2 (mul_pos (by positivity) hβ) hmeas h₂
  exact ⟨spectralWedgeIntegral _, differentiableOn_spectralWedgeIntegral hmeas h₂,
    fun x y => spectralWedgeIntegral_fourier_real hcont hf hFourier (x, y)⟩

end NonzeroQFT.SpectralWedge
end
