module

public import UniqueCFT.Lattice.Report.Lift.Adapt
import Mathlib.Tactic.Linarith

/-! Continuous admissible inputs remain admissible with a strict
error margin, uniformly over the chosen physical step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D Radial
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {Δ : ℝ} {good : ℕ → Prop}

theorem Sound.stay (h : Sound D μ Δ good) {F : Sensor P.menu.A}
    (hk : Eligible P D.slot μ F.read) :
    (∀ b, Continuous fun X => (step D μ Δ F.read X).mass b) ∧
    Floor (step D μ Δ F.read) P.menu.floor ∧
    Parity (step D μ Δ F.read) P.menu.flip ∧
    (∫ X, (step D μ Δ F.read X).distance ((P.menu.rule D.slot).sensor.read X)
      ∂μ.toMeasure) ≤ P.menu.slack/2 := by
  refine ⟨after_continuous P D.slot F n D.positive Δ _,after_floor P D.slot _ n D.positive Δ _,
    hk.flip.after _ _ _ _ _,?_⟩
  obtain ⟨s,hs⟩ := h.sample
  have hl : Floor F.read (P.menu.floor/2) :=
    fun X b => (show P.menu.floor/2 ≤ 3/4*P.menu.floor by
      linarith only [P.menu.pos]).trans (hk.lower X b)
  have he := hs.realize ((h.stable hs).mono fun _ hv => hv.1) hk.support hl hk.flip hk.near
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  let t := fun j => j + m
  have ht := hs.comp (tendsto_add_atTop_nat m)
  choose W _ hW using fun j => hm (t j) (Nat.le_add_left _ _)
  have hmix : Mixed (s ∘ t) W μ F.read := (ht.paired_continuous hW hW).mixed
  apply le_of_tendsto (ht.error_limit h.scale hW hmix D)
  filter_upwards [h.stable (ht.next h.scale D.positive)] with j hj
  exact h.margin _ hj.1 hj.2 (W j)

end UniqueCFT.Report.Lift
end
