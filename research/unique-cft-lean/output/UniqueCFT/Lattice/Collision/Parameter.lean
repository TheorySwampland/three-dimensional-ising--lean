module

public import UniqueCFT.Lattice.Collision.Regular
public import UniqueCFT.Lattice.Overlap.Dyadic
public import UniqueCFT.Observation.Overlap.Volume
public import UniqueCFT.Observation.Overlap.Congruence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform constants for the finite-grid collision estimate

The field unit, auxiliary doses, and covariance envelope use the same
sliding power. The constants can be fixed before the physical window,
the observation arrays, the moment order, or the separation threshold.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation.Collision Overlap

universe u

/-- `P` controls the unobserved buffer, `C` the site doses, and `L` the
diameter of the physical domain and the interaction range. -/
structure Parameter (ν : CriticalState) (P C L : ℝ) where
  transfer : Transfer ν
  γ : ℝ
  lower : 1 / 2 < γ
  upper : γ < 3 / 4
  A : ℝ
  J : ℝ
  ratios : Ratios transfer.b A P J
  calibration : Calibration ν γ J
  W : ℝ
  width : L ≤ W
  diameter : 2 * (A + 1) ^ 2 ≤ W
  c : ℝ
  K : ℝ
  δ : ℝ
  dose_pos : 0 < c
  moment : 1 ≤ K
  small : 0 < δ
  small_le : δ ≤ 1
  windows : GridWindows.{u} ν γ C W c K δ
  envelopeConstant : ℝ
  envelope_pos : 0 < envelopeConstant
  envelope : GridEnvelope ν γ envelopeConstant

variable {ν : CriticalState} {P C L : ℝ}

/-- Choose the geometry and retain any stronger local window property
obtained from the same dose estimate. -/
theorem parameter_exists_with (ν : CriticalState) {P : ℝ} (hP : 32 ≤ P) (C L : ℝ)
    (extra : ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hwindow : ∀ γ W : ℝ, DoseBound ν γ → 0 ≤ W →
      ∃ c K δ : ℝ, 0 < c ∧ 1 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧
        GridWindows.{u} ν γ C W c K δ ∧ extra γ W c K δ) :
    ∃ p : Parameter.{u} ν P C L, extra p.γ p.W p.c p.K p.δ := by
  obtain ⟨f⟩ := transfer_exists ν
  let A := 128 * f.b * P
  let J := 4096 * P * A * (A + 1)
  let W := max L (2 * (A + 1) ^ 2)
  have h : Ratios f.b A P J := ⟨f.large, hP, le_rfl, le_rfl⟩
  have hw : 0 ≤ W := (show 0 ≤ 2 * (A + 1) ^ 2 by positivity).trans (le_max_right _ _)
  obtain ⟨α, γ, B, E, hα, hγ, hγ', hB, hE, hslide, hd, he⟩ := sliding_dose_envelope ν
  obtain ⟨q⟩ := calibration_of_sliding (show 0 < γ by linarith) h.one_le hB
    (fun d R hd hR => (hslide d R hd hR).1)
  obtain ⟨c, K, δ, hc, hK, hδ, hδ', hwin, hextra⟩ := hwindow γ W hd hw
  exact ⟨⟨f, γ, hα.trans hγ, hγ', A, J, h, q, W, le_max_left _ _, le_max_right _ _,
    c, K, δ, hc, hK, hδ, hδ', hwin, E, hE, he⟩, hextra⟩

theorem parameter_exists (ν : CriticalState) {P : ℝ} (hP : 32 ≤ P) (C L : ℝ) :
    Nonempty (Parameter.{u} ν P C L) := by
  obtain ⟨p, _⟩ := parameter_exists_with.{u} ν hP C L (fun _ _ _ _ _ => True)
    (fun _ _ hd hw => by
      obtain ⟨c, K, δ, hc, hK, hδ, hδ', hwin⟩ := DoseBound.windows.{u} hd C hw
      exact ⟨c, K, δ, hc, hK, hδ, hδ', hwin, trivial⟩)
  exact ⟨p⟩

namespace Parameter

variable (p : Parameter.{u} ν P C L)

/-- Choose the physical width after choosing the constants. -/
def geometry {l : ℝ} (hl : 0 < l) (hδ : l ≤ p.δ) : Geometry :=
  ⟨⟨p.γ, l, p.upper, hl, hδ.trans p.small_le⟩, p.A, p.ratios.sep_large⟩

/-- Cost of a local conditional replacement on one branch. -/
def localConstant : ℝ := p.transfer.costConstant p.calibration

theorem localConstant_pos : 0 < p.localConstant :=
  p.transfer.costConstant_pos p.calibration

/-- A common base for the one-label cost and all volume losses. -/
def base : ℝ := max 1 (max (labelConstant p.K p.c) (volumeConstant L ^ 3 * p.localConstant))

theorem one_le_base : 1 ≤ p.base := le_max_left _ _

theorem label_le : labelConstant p.K p.c ≤ p.base :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem volume_le : volumeConstant L ^ 3 * p.localConstant ≤ p.base :=
  (le_max_right _ _).trans (le_max_right _ _)

end Parameter
end UniqueCFT.Lattice.Collision
end
