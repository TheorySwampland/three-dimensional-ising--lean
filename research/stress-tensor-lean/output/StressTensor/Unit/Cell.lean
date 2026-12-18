module

public import StressTensor.Unit.Channel
public import StressTensor.Unit.Window
public import StressTensor.Mirror.Amplitude
import NonzeroQFT.BalancedSusceptibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Connecting the exterior norm comparison to a physical affine cell.
All forecasts are actual orthogonal projections to the lattice spin
records immediately outside their indicated radii. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing StressTensor.Mirror StressTensor.Measurement
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology

/-- A family of cells at the origin, after the auxiliary noise is integrated out. -/
structure Cell where
  radius : ℝ → ℝ
  value : ℝ → SpinConfiguration → ℝ
  support : ∀ S, SpinLocal (box ⌊radius S⌋₊) (value S)

namespace Cell

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {j : Channel} {K : MixedKernel} {l ω δ τ : ℝ} {P : Cell}

def exterior (P : Cell) (ν : CriticalState) (S : ℝ) := forecast ν (P.support S)

/-- Support and second-moment estimates for the cells at the rounded width. -/
structure Size (P : Cell) (ν : CriticalState) (l ω : ℝ) : Prop where
  support_bound : ∃ D : ℝ, 0 < D ∧ ∀ᶠ S in atTop,
    1 ≤ P.radius S ∧ P.radius S ≤ D * width l S * (S / width l S) ^ ω
  norm_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S in atTop,
    ‖reading ν (P.support S)‖ ≤ B * width l S ^ (-3 : ℝ)

/-- Hypotheses on the separated double-mirror channel. No fit is required
at each multiple of the radius, only at one multiplier b. -/
structure MirrorFit (P : Cell) (ν : CriticalState) (j : Channel) (δ : ℝ) : Prop where
  fit : ∃ b α : ℝ, 1 < b ∧ blockRate b (3 + δ) < α ∧
    ∀ᶠ S in atTop, 0 < ‖forecast ν j.support (P.radius S)‖ ∧
      ∀ t, P.radius S ≤ t →
        α * ‖forecast ν j.support t‖ ≤ ‖forecast ν j.support (b * t)‖ ∧
        ∀ a : ℝ, ∃ d : ℝ,
          ‖P.exterior ν S (b * t) - d • forecast ν j.support (b * t)‖ ≤
            blockRate b (3 + δ) * ‖P.exterior ν S t - a • forecast ν j.support t‖

/-- Just one nonvanishing exterior measurement is required for each of
the two channels. Both of its magnetic factors stay in their original units. -/
structure Response (P : Cell) (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (w : PolarizedWindow K j.polarization) (τ : ℝ) : Prop where
  change : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
    |window ν z w.ρ w.f R (P.value S) - window ν z w.ρ w.f R (P.value R)| ≤ M * R ^ (-τ)
  limit : Tendsto (fun R => window ν z w.ρ w.f R (P.value R)) atTop
    (𝓝 (∫ p, polarizedIntegrand K j.polarization w.ρ w.f p))

theorem inside_box (s : ℝ) : Inside s (box ⌊s⌋₊) :=
  fun _ hi => mem_box_iff_latticeRadius_le.mp hi

theorem inside_one : Inside 1 (box 1) := by simpa using inside_box 1

/-- The common-line condition is sufficient for the residual estimate.
Only the residual estimate itself is needed by the subsequent argument. -/
theorem MirrorFit.of_line {b α M ε : ℝ} (hb : 1 < b) (hgap : blockRate b (3 + δ) < α)
    (he : 0 ≤ ε) (ha : ε < α) (hrate : fitRate M α ε ≤ blockRate b (3 + δ))
    (hfit : ∀ᶠ S in atTop, 1 ≤ P.radius S ∧ 0 < ‖forecast ν j.support (P.radius S)‖ ∧
      ∀ t, P.radius S ≤ t →
        α * ‖forecast ν j.support t‖ ≤ ‖forecast ν j.support (b * t)‖ ∧
        LineStep (P.exterior ν S) (forecast ν j.support) t b M ε) :
    P.MirrorFit ν j δ := by
  refine ⟨b, α, hb, hgap, ?_⟩
  filter_upwards [hfit] with S hS
  refine ⟨hS.2.1, fun t ht => ⟨(hS.2.2 t ht).1, ?_⟩⟩
  have hret (u : ℝ) (hu : P.radius S ≤ u) := (hS.2.2 u hu).1
  have hp := forecast_pos j.support (zero_lt_one.trans_le hS.1) (inside_one.mono hS.1)
    hb ((blockRate_pos hb _).trans hgap) hS.2.1 hret ht
  exact (hS.2.2 t ht).2.fit hp he ha (hret t ht) hrate

theorem Size.sublinear (hP : P.Size ν l ω) (h : Regime l ω δ τ)
    {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ S in atTop, P.radius S ≤ ρ * S := by
  obtain ⟨D, hd, hs⟩ := hP.support_bound
  exact cutoff_sublinear (s := width l) (D := 2) h.width_pos h.cutoff_lt_one hd
    ((eventually_ge_atTop 1).mono fun R hR =>
      ⟨width_pos l R, width_upper h.width_lt_one.le hR⟩) (hs.mono fun _ hu => hu.2) hρ

/-- Unit (5) for the original lattice predictions, uniformly in the width
chosen from the same doubling interval. -/
theorem Size.estimate (hP : P.Size ν l ω) (h : Regime l ω δ τ)
    (hm : P.MirrorFit ν j δ) :
    ∃ c, ExteriorEstimate (P.exterior ν) (forecast ν j.support) c τ := by
  obtain ⟨D, hd, hs⟩ := hP.support_bound
  obtain ⟨B, hb, hn⟩ := hP.norm_bound
  obtain ⟨b, α, hB, hgap, hfit⟩ := hm.fit
  refine exterior_of_mirror h hd hb hB hgap
    (hs.mono fun S hS => ⟨zero_lt_one.trans_le hS.1, hS.2⟩) ?_
    (hfit.mono fun _ hS => hS.1) (hfit.mono fun _ hS t ht => (hS.2 t ht).1) ?_ ?_
  · exact hn.mono fun S hS => (Q_norm_le _ _).trans hS
  · filter_upwards [hs] with S hS u t hu ht d
    exact Q_difference ν (P.support S) j.support ((inside_box _).mono hu)
      (inside_one.mono (hS.1.trans hu)) ht d
  exact hfit.mono fun _ hf t ht => (hf.2 t ht).2

/-- Fixing the coefficient from one signed window needs no TT formula,
no joint reflection positivity and no initial lower bound for L. -/
theorem fixed_of_window {w : PolarizedWindow K j.polarization} {L : ℝ → ℝ}
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (hL : ∀ᶠ R in atTop, 0 < L R)
    (h : Regime l ω δ τ) (hP : P.Size ν l ω) (hm : P.MirrorFit ν j δ)
    (hw : P.Response ν z w τ)
    (hz : Tendsto (fun R => window ν z w.ρ w.f R j.raw / L R)
      atTop (𝓝 (-(∫ p, polarizedIntegrand K j.polarization w.ρ w.f p)))) :
    ∃ c ℓ, ExteriorEstimate (P.exterior ν) (forecast ν j.support) c τ ∧ Fixed c L τ ℓ := by
  obtain ⟨c, hc⟩ := hP.estimate h hm
  obtain ⟨M, hM, hchange⟩ := hw.change
  have hs : ∀ᶠ S : ℝ in atTop, Inside (1 / 8 * S) (box ⌊P.radius S⌋₊) :=
    (hP.sublinear h (by norm_num : (0 : ℝ) < 1 / 8)).mono fun _ ht => (inside_box _).mono ht
  obtain ⟨_, hcomp⟩ := comparison_of_exterior hl w.inner w.family w.outer
    P.support j.support hs inside_one hc hM hchange
  obtain ⟨ℓ, hℓ⟩ := hcomp.fixed_of_probe h.power hL w.negative.ne hw.limit hz
  exact ⟨c, ℓ, hc, hℓ⟩

/-- When the variable-unit lattice moments are already available on
moving sites, even the raw window limit follows from them. -/
theorem fixed_of_moving {w : PolarizedWindow K j.polarization} {L : ℝ → ℝ × ℝ}
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (hL : ∀ᶠ R in atTop, 0 < j.amount (L R))
    (h : Regime l ω δ τ) (hP : P.Size ν l ω) (hm : P.MirrorFit ν j δ)
    (hw : P.Response ν z w τ) (hx : MovingScaleLimit ν z L K) :
    ∃ c ℓ, ExteriorEstimate (P.exterior ν) (forecast ν j.support) c τ ∧
      Fixed c (fun R => j.amount (L R)) τ ℓ :=
  fixed_of_window hl hL h hP hm hw (j.raw_limit hx w)

end Cell
end StressTensor.Unit
end
