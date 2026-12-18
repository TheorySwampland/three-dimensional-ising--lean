module

public import StressTensor.Unit.Cell
public import StressTensor.Mirror.Block
public import StressTensor.Mirror.Parameter
import Mathlib.Tactic.Linarith

/-! A single compact limit comparison supplies the lattice residual
fit for every sufficiently large affine cell in the correct character. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTModel.Ising3D
open StressTensor.Mirror
open scoped Topology

def Channel.frame : Channel → Frame
  | .bond => .tilted
  | .face => .axis

theorem Channel.character (j : Channel) : Character j.frame j.raw := by
  cases j
  · exact diagonal_character
  exact face_character

namespace Cell.MirrorFit

variable {ν : CriticalState} {j : Channel} {P : Cell} {b δ α κ : ℝ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- All time-dependent observables remain in the same symmetry class as
the one-ring observable. Only the actual one-ring norm needs retention. -/
theorem of_block (hb : 1 < b) (hgap : blockRate b (3 + δ) < α)
    (hr : Tendsto P.radius atTop atTop)
    (hc : ∀ᶠ S in atTop, Character j.frame (P.value S))
    (hy : ∀ᶠ t : ℝ in atTop, 0 < ‖forecast ν j.support t‖ ∧
      α * ‖forecast ν j.support t‖ ≤ ‖forecast ν j.support (b * t)‖)
    (h : ∀ᶠ t : ℝ in atTop, BlockFit (unitRim ν j.frame t) (Q ν (b*t)) α
      (blockRate b (3 + δ))) :
    P.MirrorFit ν j δ := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hy.and h)
  refine ⟨b, α, hb, hgap, ?_⟩
  filter_upwards [hc, hr.eventually (eventually_ge_atTop t₀),
    hr.eventually (eventually_ge_atTop 1)] with S hS ht hs
  refine ⟨(ht₀ _ ht).1.1, fun t hu => ?_⟩
  obtain ⟨⟨hp, hret⟩, hf⟩ := ht₀ t (ht.trans hu)
  have h₁ := hs.trans hu
  exact ⟨hret, hf.lattice hb (zero_lt_one.trans_le h₁) (P.support S) j.support hS j.character
    ((Cell.inside_box _).mono hu) (Cell.inside_one.mono h₁) hp hret⟩

/-- The pairing input has a strict power gap δ. Half this gap suffices
for the affine-cell estimate after the fixed block ratio is chosen. -/
theorem of_compact (hb : Admissible b κ δ)
    (hr : Tendsto P.radius atTop atTop)
    (hc : ∀ᶠ S in atTop, Character j.frame (P.value S))
    (hy : ∀ᶠ t : ℝ in atTop, 0 < ‖forecast ν j.support t‖ ∧
      threshold b κ * ‖forecast ν j.support t‖ ≤ ‖forecast ν j.support (b * t)‖)
    (h : CompactLine ν j.frame b H (leading b) (remainder b δ)) :
    P.MirrorFit ν j (δ / 2) := by
  have hb' : 1 < b := by linarith only [hb.large]
  have he := remainder_nonneg (zero_lt_one.trans hb') δ
  exact of_block hb' hb.gap hr hc hy
    (h.eventually_fit he (by linarith only [he, hb.error]) hb.fit)

end Cell.MirrorFit
end StressTensor.Unit
end
