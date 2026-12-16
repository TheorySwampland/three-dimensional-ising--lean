module

public import UniqueCFT.Analysis.ObservationScaleDecay

/-! Passing from a family of finite observation estimates to one
vanishing sequence for an arbitrary real-valued observable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter
open scoped Topology

/-- A finite admissible observation window, with all three lengths dyadic. -/
structure Observation.Window (N M L h : ℝ) : Prop where
  dyadicN : ∃ a : ℕ, N = (2 : ℝ)^a
  dyadicM : ∃ b : ℕ, M = (2 : ℝ)^b
  dyadicL : ∃ c : ℕ, L = (2 : ℝ)^c
  hM : 1 ≤ M
  hMN : M ≤ N
  hL : 1 ≤ L
  hh : 0 < h
  hh₁ : h ≤ 1
  hNLh : N * L * h ≤ 1
  hLocal : M ^ 2 * L * h / N ≤ 1

/-- All the finite side conditions hold eventually in an admissible regime. -/
theorem ObservationRegime.eventually_window {N M L h : ℕ → ℝ}
    (r : ObservationRegime N M L h) :
    ∀ᶠ k in atTop, Observation.Window (N k) (M k) (L k) (h k) := by
  filter_upwards [r.largeN.eventually (eventually_ge_atTop 1),
    r.largeM.eventually (eventually_ge_atTop 1), r.largeL.eventually (eventually_ge_atTop 1),
    r.smallStep.eventually_le_const zero_lt_one,
    r.smallThickness.eventually_le_const zero_lt_one,
    r.smallDeformation.eventually_le_const zero_lt_one,
    r.smallLocal.eventually_le_const zero_lt_one] with k hN hM hL hh hMN hNLh hlocal
  exact ⟨r.dyadicN k, r.dyadicM k, r.dyadicL k, hM,
    (div_le_one (zero_lt_one.trans_le hN)).mp hMN, hL, r.step_pos k, hh, hNLh, hlocal⟩

/-- The estimate may hold only for sufficiently small positive losses and
sufficiently high screening orders. Its constant may depend on both, on the
observable, and on the chosen regime, but not on the sequence index. -/
def ObservationBound (q η : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < 1/2 → δ < δ₀ →
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ < j → ∀ N M L h : ℕ → ℝ, ObservationRegime N M L h →
      ∃ C : ℝ, ∀ᶠ k in atTop, |F (h k)| ≤ C * observationError q η δ j (N k) (M k) (L k) (h k)

namespace ObservationBound

variable {q η : ℝ} {F : ℝ → ℝ}

/-- It suffices to control finite windows past fixed size and smallness
thresholds. These thresholds may depend on the loss and screening order. -/
theorem of_finite
    (hbound : ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ j : ℕ, 0 < j →
      ∃ C R ε : ℝ, 0 < ε ∧ ∀ N M L h : ℝ, Observation.Window N M L h →
        R ≤ N → R ≤ M → R ≤ L → h < ε → M / N < ε → N * L * h < ε →
        M ^ 2 * L * h / N < ε → |F h| ≤ C * observationError q η δ j N M L h) :
    ObservationBound q η F := by
  refine ⟨1, zero_lt_one, fun δ hδ hδ' _ => ⟨0, ?_⟩⟩
  intro j hj N M L h r
  obtain ⟨C, R, ε, hε, hb⟩ := hbound δ hδ hδ' j hj
  refine ⟨C, ?_⟩
  filter_upwards [r.eventually_window, r.largeN.eventually (eventually_ge_atTop R),
    r.largeM.eventually (eventually_ge_atTop R), r.largeL.eventually (eventually_ge_atTop R),
    r.smallStep.eventually_lt_const hε, r.smallThickness.eventually_lt_const hε,
    r.smallDeformation.eventually_lt_const hε, r.smallLocal.eventually_lt_const hε]
    with k w hN hM hL hh hMN hNLh hlocal
  exact hb _ _ _ _ w hN hM hL hh hMN hNLh hlocal

/-- A bound on every finite window is a convenient special case. -/
theorem of_window
    (hbound : ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ j : ℕ, 0 < j →
      ∃ C : ℝ, ∀ N M L h : ℝ, Observation.Window N M L h →
        |F h| ≤ C * observationError q η δ j N M L h) :
    ObservationBound q η F := by
  apply of_finite
  intro δ hδ hδ' j hj
  obtain ⟨C, hb⟩ := hbound δ hδ hδ' j hj
  exact ⟨C, 0, 1, zero_lt_one, fun N M L h w _ _ _ _ _ _ _ => hb N M L h w⟩

/-- No extra relation between the exponents is required to make the
difference quotient tend to zero along a positive sequence. -/
theorem vanishing (hb : ObservationBound q η F) (hq : 1 < q) (hη : 0 < η) :
    ∃ h : ℕ → ℝ, (∀ k, 0 < h k) ∧ Tendsto h atTop (𝓝 0) ∧
      Tendsto (fun k => F (h k)) atTop (𝓝 0) := by
  obtain ⟨δ₀, hδ₀, hbound⟩ := hb
  obtain ⟨s, hs, hδ, hj⟩ := Observation.Exponents.exists_valid hq hη hδ₀ 0
  obtain ⟨j₀, hbound⟩ := hbound s.δ hs.hδ hs.hδ' hδ
  let t := {s with j := s.j + j₀}
  have ht : t.Valid q η := by
    refine ⟨hs.hd, hs.hA, hs.hB, hs.hη, hs.hq, hs.hδ, hs.hδ', hs.loss, hs.hj.trans_le ?_⟩
    change (s.j : ℝ) ≤ ((s.j + j₀ : ℕ) : ℝ)
    exact_mod_cast Nat.le_add_right s.j j₀
  obtain ⟨C, hC⟩ := hbound t.j (by change j₀ < s.j + j₀; omega) _ _ _ _ ht.regime
  refine ⟨t.h, ht.regime.step_pos, ht.regime.smallStep,
    (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hC
    (by simpa only [mul_zero] using ht.decay.const_mul C)

end ObservationBound
end UniqueCFT
end
