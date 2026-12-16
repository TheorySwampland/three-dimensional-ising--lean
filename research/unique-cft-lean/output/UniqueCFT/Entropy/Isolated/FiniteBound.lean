module

public import UniqueCFT.Entropy.Isolated.Represent
import Mathlib.Tactic.Linarith

/-! The cap estimate for a sequence of finite lengths. At stage j,
the available length at radius R is (1/2)^j R. This length doubles
when the radius quadruples and j increases by one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Planar Pulse PulseWord.Algebra Geometry.Pulse MeasureTheory Set
open scoped ENNReal

variable {g : ℕ → ℝ → ℝ} {R : ℝ} {j : ℕ}

def finiteSeries (g : ℕ → ℝ → ℝ) (R : ℝ) (j : ℕ) :=
  g j R + ∑' n : ℕ, g (n+j) (4^n*R)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

def FiniteBoundAt (Ω : H) (M : Set ℂ → VonNeumannAlgebra H)
    (g : ℕ → ℝ → ℝ) (R : ℝ) (j : ℕ) : Prop :=
  ∀ {L m e : ℝ}, 0 < m → 2*m < L → 0 < e → e < R → 2*R*e < m^2 →
    chargeAt Ω (M (above 0)).commutant (M (capWindow (2*R) L)).commutant
      (M (shallowWindow L m e)) ≤
        ENNReal.ofReal ((1+2*L/((1/2)^j*R)) * finiteSeries g R j)

theorem FiniteBoundAt.transport {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Ω' : K} {N : Set ℂ → VonNeumannAlgebra K}
    (h : FiniteBoundAt Ω M g R j) (e : H ≃ₗᵢ[ℂ] K) (hΩ : ‖Ω‖ = 1) (he : e Ω = Ω')
    (hN : ∀ U, IsOpen U → N U = represent e (M U)) : FiniteBoundAt Ω' N g R j := by
  intro L m d hm hl hd hr hs
  rw [← he,hN _ (open_above _),hN _ (open_capWindow _ _),hN _ (open_shallowWindow _ _ _),
    represent_commutant,represent_commutant,chargeAt_represent e hΩ]
  exact h hm hl hd hr hs

theorem finiteSeries_nonneg (h : ∀ n : ℕ, 0 ≤ g (n+j) (4^n*R)) :
    0 ≤ finiteSeries g R j :=
  add_nonneg (by simpa using h 0) (tsum_nonneg h)

theorem isolatedCost_of_finite
    (h : ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), FiniteBoundAt Ω M g R 0) :
    IsolatedCost Ω M := by
  intro L m e r s hm hl he hr hs hx
  have hp : Ioo r s ⊆ Ioi (0:ℝ) := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (he.trans hr).le)
  have ht := ae_restrict_of_ae_restrict_of_subset hp h
  have hv := isOpen_Ioo.measure_pos (μ := volume) (nonempty_Ioo.mpr hs)
  have : NeZero (volume.restrict (Ioo r s)) := ⟨mt Measure.restrict_eq_zero.mp hv.ne'⟩
  obtain ⟨R,hR,hb⟩ := ((ae_restrict_mem measurableSet_Ioo).and ht).exists
  exact ⟨R,hR,ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hb hm hl he (hr.trans hR.1) (by nlinarith only [hx,hR.2,he]))⟩

end UniqueCFT.Entropy.Isolated
end
