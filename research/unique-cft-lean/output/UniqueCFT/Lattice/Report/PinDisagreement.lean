module

public import UniqueCFT.Lattice.Report.Disagreement
public import UniqueCFT.Lattice.Report.PinLaw
public import UniqueCFT.Lattice.Report.PinJoin

/-! One-site exploration inequality on the actual spin space. If
different revealed values can increase a comparison by at most d,
only ηd is paid, where η controls the one-cell marginal comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D
open Entropy (Pattern readPattern cylinder)
open Collar (givenPins)

variable (ν : CriticalState) {A B S : Finset Site}
  {X Y f : SpinConfiguration → ℝ} {α η d : ℝ}

theorem pin_disagreement (lx : SpinLocal B X) (ly : SpinLocal B Y) (lf : SpinLocal S f)
    (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ) (hf : ∀ σ, |f σ| ≤ 1)
    (hp : 0 < ∫ σ, X σ ∂ν.val.toMeasure) (hq : 0 < ∫ σ, Y σ ∂ν.val.toMeasure)
    (hd : 0 < d)
    (ht : ∀ g, SpinLocal A g → (∀ σ, |g σ| ≤ 1) →
      |weightedMean ν X g - weightedMean ν Y g| ≤ η)
    (hs : CompareOn ν A X Y f α)
    (hm : ∀ a b : Pattern A,
      0 < (∫ σ in cylinder a, X σ ∂ν.val.toMeasure) →
      0 < (∫ σ in cylinder b, Y σ ∂ν.val.toMeasure) →
      |givenPins ν a X f - givenPins ν b Y f| ≤ α + d) :
    |weightedMean ν X f - weightedMean ν Y f| ≤ α + η * d := by
  rw [← pinLaw_tower ν A lx lf hx hf hp, ← pinLaw_tower ν A ly lf hy hf hq]
  refine disagreement_bound (pinLaw_nonneg ν hx) (pinLaw_nonneg ν hy)
    (pinLaw_total ν A lx hp) (pinLaw_total ν A ly hq) hd ?_ ?_ ?_
  · intro g hg
    rw [pinLaw_average ν lx, pinLaw_average ν ly]
    exact ht _ (fun σ τ he => congrArg g (Transfer.reads_pattern A σ τ he)) (fun _ => hg _)
  · exact fun a ha hb => hs a (pinLaw_pos ν a hp ha) (pinLaw_pos ν a hq hb)
  · exact fun a b ha hb => hm a b (pinLaw_pos ν a hp ha) (pinLaw_pos ν b hq hb)

end UniqueCFT.Report
end
