module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Basic
public import StressTensor.ParityBridge.Selection

/-! The spin and two coordinate characters of a detected state determine
the two possible color parities of a folded word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Cone StressTensor.ParityBridge

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {x : Space μ}
    {n : ℕ} {c : Fin n → Fin 4} {f : Fin n → RealTest}

theorem parity_of_wide (hx : Wide hμ x)
    (h : (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0) :
    parity c = first ∨ parity c = second := by
  have match_sign {τ : TemperedField → TemperedField} {s t : ℝ}
      (hp : MeasurePreserving τ μ.toMeasure μ.toMeasure)
      (hs : ∀ᵐ ω ∂μ.toMeasure, x.val (τ ω) = s * x.val ω)
      (ht : ∀ ω, word c f (τ ω) = t * word c f ω) : s * t = 1 := by
    have hm : AEStronglyMeasurable (fun ω => x.val ω * word c f ω) (μ.toMeasure.map τ) := by
      rw [hp.map_eq]
      exact (Integrable.of_integral_ne_zero h).aestronglyMeasurable
    have hi := integral_map hp.aemeasurable hm
    rw [hp.map_eq] at hi
    apply mul_right_cancel₀ h
    rw [one_mul, ← integral_const_mul, hi]
    apply integral_congr_ae
    filter_upwards [hs] with ω he
    rw [he, ht, mul_mul_mul_comm]
  have odd (v : Point 2) (hv : reflect hμ v x = -x) :
      ∀ᵐ ω ∂μ.toMeasure, x.val ((mirror v).sample ω) = (-1 : ℝ) * x.val ω := by
    have he := reflectLp_ae hμ v x.val
    rw [← reflect_val, hv] at he
    filter_upwards [he, Lp.coeFn_neg x.val] with ω hω hw
    rw [neg_one_mul]
    exact hω.symm.trans hw
  have even : ∀ᵐ ω ∂μ.toMeasure, x.val (-ω) = (1 : ℝ) * x.val ω := by
    have he := spinLp_ae hμ x.val
    rw [← spin_val, show spin hμ x = x from hx.even] at he
    exact he.symm.mono fun ω hω => hω.trans (one_mul _).symm
  have h₀ := match_sign (neg_preserving hμ) even (word_flip_character c f)
  have h₁ := match_sign ((mirror (axis 0)).preserving hμ) (odd _ hx.first)
    (word_first_character c f)
  have h₂ := match_sign ((mirror (axis 1)).preserving hμ) (odd _ hx.second)
    (word_second_character c f)
  rw [neg_one_mul] at h₁ h₂
  exact parity_of_character (by simpa using h₀) (neg_eq_iff_eq_neg.mp h₁)
    (neg_eq_iff_eq_neg.mp h₂)

end StressTensor.IsingIII.RadialSpin.Pseudo
end
