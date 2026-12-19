module

public import StressTensor.IsingIII.Score.CrossSupport

/-! The cross term between two normalized profiles at distinct centers
vanishes after scaling by the two-point exponent. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Shear.Fusion (transport)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

/-- The unscaled cross term has a finite limit given by the magnetic kernel. -/
theorem cross_tendsto (h : IsMagneticCFTLimit ν z μ R Δ)
    {p q : Point 2} (hpq : p ≠ q) {f g : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : HasCompactSupport (g : Point 2 → ℝ))
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : (∫ x, f x) = 1) (hgm : (∫ x, g x) = 1) :
    Tendsto (fun s : Set.Ioi (0 : ℝ) =>
      mixedMoment μ ![transport p s.property f, transport q s.property g])
      atBot (𝓝 (radius (p - q) ^ (-2 * Δ))) := by
  obtain ⟨K, hK, _, hpair⟩ := h.2.2.1.2
  have hx : Function.Injective (![p,q] : Config 2 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [hpq, Ne.symm hpq] at hij ⊢
  have ht := transported_moment_tendsto hK hx ![f,g]
    (by intro i; fin_cases i; exact hf; exact hg)
    (by intro i; fin_cases i; exact hf0; exact hg0)
    (by intro i; fin_cases i; exact hfm; exact hgm)
  rw [hpair p q hpq] at ht
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  congr 1
  funext i
  fin_cases i <;> rfl

/-- All normalized cross terms between distinct centers tend to zero. -/
theorem cross_zero (h : IsMagneticCFTLimit ν z μ R Δ) (hΔ : 0 < Δ)
    {p q : Point 2} (hpq : p ≠ q) {f g : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : HasCompactSupport (g : Point 2 → ℝ))
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : (∫ x, f x) = 1) (hgm : (∫ x, g x) = 1) :
    Tendsto (fun s : Set.Ioi (0 : ℝ) =>
      (s.val : ℝ) ^ (2 * Δ) * mixedMoment μ ![transport p s.property f, transport q s.property g])
      atBot (𝓝 0) := by
  have hs : Tendsto (fun s : Set.Ioi (0 : ℝ) => s.val) atBot (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun s => hb.trans s.property, ?_⟩
    intro b hb
    filter_upwards [eventually_le_atBot (⟨b / 2, half_pos hb⟩ : Set.Ioi (0 : ℝ))] with s hsb
    exact lt_of_le_of_lt hsb (half_lt_self hb)
  have he : 0 < 2 * Δ := by positivity
  have ht := (hs.rpow_const (Or.inr he.le)).mul (cross_tendsto h hpq hf hg hf0 hg0 hfm hgm)
  rwa [Real.zero_rpow he.ne', zero_mul] at ht

end StressTensor.IsingIII.Score
end
