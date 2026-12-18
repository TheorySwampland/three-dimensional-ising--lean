module

public import StressTensor.Unit.Signed
public import StressTensor.Unit.Fixed

/-! Concretely measured exterior probes of either sign. The number of
magnetic factors can be arbitrary. The scalar units are read from the
same lattice observables as the mixed limits. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit.Cell

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Mirror StressTensor.Measurement
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {K : MixedKernel} {P : Cell} {L : ℝ → ℝ × ℝ} {j : Channel} {τ l ω δ : ℝ}

structure Witness (P : Cell) (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (L : ℝ → ℝ × ℝ) (j : Channel) (τ : ℝ) where
  m : ℕ
  ρ : RealTest
  f : Fin m → RealTest
  family : IsCompactFamily f
  inner : ∀ x ∈ tsupport (ρ : Point 2 → ℝ), ‖x‖ < 1 / 8
  outer : ∀ i, ∀ y ∈ tsupport (f i : Point 2 → ℝ), 1 / 2 < ‖y‖
  value : ℝ
  nonzero : value ≠ 0
  change : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
    |window ν z ρ f R (P.value S) - window ν z ρ f R (P.value R)| ≤ M * R ^ (-τ)
  limit : Tendsto (fun R => window ν z ρ f R (P.value R)) atTop (𝓝 value)
  raw : Tendsto (fun R => window ν z ρ f R j.raw / j.amount (L R)) atTop (𝓝 (-value))

def Response.witness {w : PolarizedWindow K j.polarization}
    (hw : P.Response ν z w τ) (hm : MovingScaleLimit ν z L K) : P.Witness ν z L j τ :=
  ⟨2, w.ρ, w.f, w.family, w.inner, w.outer, _, w.negative.ne, hw.change, hw.limit,
    j.raw_limit hm w⟩

theorem Witness.signed (w : P.Witness ν z L j τ)
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (h : Regime l ω δ τ) (hP : P.Size ν l ω) (hm : P.MirrorFit ν j δ) :
    ∃ c ℓ, ExteriorEstimate (P.exterior ν) (forecast ν j.support) c τ ∧
      FixedSigned c (fun R => j.amount (L R)) τ ℓ := by
  obtain ⟨c, hc⟩ := hP.estimate h hm
  obtain ⟨M, hM, hchange⟩ := w.change
  have hs : ∀ᶠ S : ℝ in atTop, Inside (1 / 8 * S) (box ⌊P.radius S⌋₊) :=
    (hP.sublinear h (by norm_num : (0 : ℝ) < 1 / 8)).mono fun _ ht => (inside_box _).mono ht
  obtain ⟨_, hcomp⟩ := comparison_of_exterior hl w.inner w.family w.outer
    P.support j.support hs inside_one hc hM hchange
  obtain ⟨ℓ, hℓ⟩ := hcomp.signed_of_probe h.power w.nonzero w.limit w.raw
  exact ⟨c, ℓ, hc, hℓ⟩

structure SignedEstimate (P : Cell) (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (L : ℝ → ℝ × ℝ) (j : Channel) (τ : ℝ) : Prop where
  geometry : ∃ l ω δ, Regime l ω δ τ ∧ P.Size ν l ω ∧ P.MirrorFit ν j δ
  probe : Nonempty (P.Witness ν z L j τ)

theorem Estimate.signed (h : P.Estimate ν z K j τ) (hm : MovingScaleLimit ν z L K) :
    P.SignedEstimate ν z L j τ := by
  obtain ⟨_, hw⟩ := h.probe
  exact ⟨h.geometry, ⟨hw.witness hm⟩⟩

theorem SignedEstimate.power (h : P.SignedEstimate ν z L j τ) : 0 < τ := by
  obtain ⟨_, _, _, hr, _⟩ := h.geometry
  exact hr.power

theorem SignedEstimate.fixed (h : P.SignedEstimate ν z L j τ)
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) :
    ∃ c ℓ, ExteriorEstimate (P.exterior ν) (forecast ν j.support) c τ ∧
      FixedSigned c (fun R => j.amount (L R)) τ ℓ := by
  obtain ⟨_, _, _, hr, hs, hm⟩ := h.geometry
  obtain ⟨w⟩ := h.probe
  exact w.signed hl hr hs hm

end StressTensor.Unit.Cell
end
