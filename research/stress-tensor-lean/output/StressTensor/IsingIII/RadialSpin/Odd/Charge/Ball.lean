module

public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Main
import Mathlib.Tactic.Linarith

/-! A rotation about a translated point differs from a rotation about
the origin by constant weights. Both terms vanish for a neutral current. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d R r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {J : Field μ} {χ : RealTest} {u : Space μ}
    {q : Point 2} {F G H : Ambient μ}

theorem Neutral.ball (h : Neutral hμ hs d J u χ)
    (hJ : ∀ i j, Mode hs d (J i j)) (hχ : Cutoff χ)
    (hR : 0 < R) (hr : 0 < r) (hb : r ≤ R/1024)
    (hG : G ∈ localSpace μ (outsideAt q R)) (i j : Fin 3) :
    Odd.rotation hμ hs d J r (rescale χ q R hχ.compact hR)
      (insertAt hμ hs Δ u q r) G i j = 0 := by
  have ht := div_pos hr hR
  have hl : r/R ≤ 1/1024 := (div_le_iff₀ hR).mpr (by linarith only [hb])
  obtain ⟨hc, ha⟩ := h ht hl (unplace_outside hμ hs hR hG)
  have he (k : Fin 3) : moment hμ hs d J r (rescale χ q R hχ.compact hR)
      (insertAt hμ hs Δ u q r) G (fun _ => 1) k = 0 := by
    have hz := hc k
    rw [moment_rescale_one hμ hs hJ hχ.compact hR ht ht, mul_div_cancel₀ r hR.ne'] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Real.rpow_pos_of_pos hR _).ne'
  have hz := ha i j
  rw [rotation_rescale hμ hs hJ hχ.compact hR ht ht, mul_div_cancel₀ r hR.ne', he, he,
    mul_zero, mul_zero, sub_zero, sub_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.rpow_pos_of_pos hR _).ne'

theorem Neutral.isolated (h : Neutral hμ hs d J u χ)
    (hJ : ∀ i j, Mode hs d (J i j)) (hχ : Cutoff χ)
    (hR : 0 < R) (hr : 0 < r) (hb : r ≤ R/1024)
    (hH : H ∈ localSpace μ (outsideAt q R))
    (he : ∀ U : Ambient μ, Bounded U →
      bind U F G = bind U (insertAt hμ hs Δ u q r) H) (i j : Fin 3) :
    Odd.rotation hμ hs d J r (rescale χ q R hχ.compact hR) F G i j = 0 := by
  have hz := h.ball hμ hs hJ hχ hR hr hb hH i j
  simp only [Odd.rotation, moment] at hz ⊢
  simp_rw [fun k l x => he _ (insert_bounded hμ hs (hJ k l) x r)]
  exact hz

end StressTensor.IsingIII.RadialSpin.Odd
end
