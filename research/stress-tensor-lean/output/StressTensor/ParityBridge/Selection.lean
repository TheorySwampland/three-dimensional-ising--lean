module

public import StressTensor.ParityBridge.Character
public import StressTensor.Cone.Spherical

/-! Orthogonality of distinct characters for the actual continuum law.
Only spin parity and two mirror equations are needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.ParityBridge

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Cone

variable {n : ℕ} {c : Fin n → Fin 4}

theorem parity_of_character (h : character flipSign (parity c) = 1)
    (h₁ : character firstSign (parity c) = -1)
    (h₂ : character secondSign (parity c) = -1) :
    parity c = first ∨ parity c = second := by
  have hb (i : Fin 4) : parity c i = 0 ∨ parity c i = 1 := by unfold parity; omega
  have hchars := And.intro h (And.intro h₁ h₂)
  rcases hb 0 with h0 | h0 <;> rcases hb 1 with h1 | h1 <;>
    rcases hb 2 with h2 | h2 <;> rcases hb 3 with h3 | h3 <;>
    norm_num [character, flipSign, firstSign, secondSign, h0, h1, h2, h3] at hchars
  · left
    funext i
    fin_cases i <;> assumption
  · right
    funext i
    fin_cases i <;> assumption

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x : Space μ} {f : Fin n → RealTest}

private theorem same_character {τ : TemperedField → TemperedField} {s t : ℝ}
    (hp : MeasurePreserving τ μ.toMeasure μ.toMeasure)
    (hx : ∀ᵐ ω ∂μ.toMeasure, x.val (τ ω) = s * x.val ω)
    (hw : ∀ ω, word c f (τ ω) = t * word c f ω)
    (h : (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0) : s * t = 1 := by
  have hm : AEStronglyMeasurable (fun ω => x.val ω * word c f ω) (μ.toMeasure.map τ) := by
    rw [hp.map_eq]
    exact (Integrable.of_integral_ne_zero h).aestronglyMeasurable
  apply mul_right_cancel₀ h
  rw [one_mul, ← integral_const_mul]
  refine Eq.trans ?_ ((integral_map hp.aemeasurable hm).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hx] with ω hω
    simp only [hω, hw]
    ring
  rw [hp.map_eq]

private theorem reflected_ae (v : QFTInfra.Foundation.Point 2)
    (hx : reflect hμ v x = -x) :
    ∀ᵐ ω ∂μ.toMeasure, x.val ((mirror v).sample ω) = (-1 : ℝ) * x.val ω := by
  have h := reflectLp_ae hμ v x.val
  rw [← reflect_val, hx] at h
  filter_upwards [h, Lp.coeFn_neg x.val] with ω hω he
  rw [neg_one_mul]
  exact hω.symm.trans he

theorem parity_of_sector (hx : Shear.Sector hμ x)
    (h : (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0) :
    parity c = first ∨ parity c = second := by
  have hf : ∀ᵐ ω ∂μ.toMeasure, x.val (-ω) = (1 : ℝ) * x.val ω := by
    have he := spinLp_ae hμ x.val
    rw [← spin_val, show spin hμ x = x from hx.even] at he
    filter_upwards [he] with ω hω
    rw [one_mul]
    exact hω.symm
  have h₀ := same_character (neg_preserving hμ) hf (word_flip_character c f) h
  have h₁ := same_character ((mirror (axis 0)).preserving hμ)
    (reflected_ae _ hx.first) (word_first_character c f) h
  have h₂ := same_character ((mirror (axis 1)).preserving hμ)
    (reflected_ae _ hx.second) (word_second_character c f) h
  rw [neg_one_mul] at h₁ h₂
  exact parity_of_character (by simpa using h₀) (neg_eq_iff_eq_neg.mp h₁)
    (neg_eq_iff_eq_neg.mp h₂)

theorem parity_of_nonzero (hx : Lowest hμ hcf x)
    (h : (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0) :
    parity c = first ∨ parity c = second :=
  parity_of_sector hx.1 h

end StressTensor.ParityBridge
end
