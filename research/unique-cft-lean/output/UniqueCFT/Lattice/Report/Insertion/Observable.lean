module

public import UniqueCFT.Lattice.Report.Insertion.Instrument
public import UniqueCFT.Lattice.Report.Insertion.Iterate
public import UniqueCFT.Lattice.Report.Insertion.Even

/-! The observable part of each calibrated iterate is exactly the
observable part at fixed gain. If the physical instrument direction
contracts, the entire unseen kernel decays under iteration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Filter
open QFTModel.Ising3D.QuantumFieldTheory
open Projection (instrument observe symmetry symmetry_instrument)
open scoped Classical Topology

set_option synthInstance.maxHeartbeats 100000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {μ : FieldLaw} {K : Kernel P.menu.A} {Δ : ℝ}
    {D : Radial.Step P n w a} {u : Radial.Space P.menu.A}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {Y : ∀ j, Allowed P (s j*n)}
    (hm : Mixed s W μ K) (hy : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hK : ∀ᵐ X ∂μ.toMeasure, after P D.slot K n D.positive Δ (D.gain u) X = K X)
    (hs : IsScaleCovariant μ Δ) (hi : Interior P D.slot n) (ht : D.Transfer u)

include hm hy hu hK hs ht

theorem Mixed.even_instrument (L : Direction P D.slot) :
    D.evenDerivative u (instrument h w a L) =
      instrument h w a (calibratedDirection D u h hi L) := by
  rw [D.evenDerivative_apply,symmetry_instrument h w a ht.ratio,
    hm.derivative_instrument hy hu h hK hs hi ht,symmetry_instrument h w a ht.ratio]

include hi in
theorem Mixed.even_difference (v : Radial.Space P.menu.A) :
    ∃ L, D.evenDerivative u v - D.evenFixedPart u v = instrument h w a L := by
  rw [D.evenDerivative_apply,D.evenFixedPart_apply,← map_sub,Radial.Step.fixedPart,
    sub_apply,sub_sub_cancel,hm.correction_instrument hy hu h hK hs hi ht,
    symmetry_instrument h w a ht.ratio]
  exact ⟨_,rfl⟩

include hi in
theorem Mixed.observe_fixed (v : Radial.Space P.menu.A) :
    observe h w a (D.derivativeLimit u v) = observe h w a (D.fixedPart u v) := by
  rw [Radial.Step.fixedPart,sub_apply,map_sub,hm.correction_instrument hy hu h hK hs hi ht,
    Projection.observe_instrument h w a ht.ratio,sub_zero]

include hi in
theorem Mixed.observe_power (v : Radial.Space P.menu.A) (l : ℕ) :
    observe h w a ((D.evenDerivative u ^ l) v) =
      observe h w a ((D.evenFixedPart u ^ l) v) :=
  Scaling.observed_power (symmetry_instrument h w a ht.ratio)
    (hm.even_instrument hy hu h hK hs hi ht) (hm.even_difference hy hu h hK hs hi ht) v l

theorem Mixed.observe_decay {p : Direction P D.slot → ℝ} {M ρ : ℝ}
    (hM : 0 ≤ M) (hp : 0 ≤ ρ) (hr : ρ < 1)
    (hb : ∀ L, (∑ y, ‖L.vector μ y‖) ≤ M * p L)
    (hd : ∀ L, p (calibratedDirection D u h hi L) ≤ ρ * p L) :
    ∀ v, observe h w a v = 0 →
      Tendsto (fun l : ℕ => (D.evenDerivative u ^ l) v) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb'⟩ := Projection.instrument_norm h w a ht.ratio
  refine Scaling.observed_decay (B := (symmetry P w a).comp (D.derivativeLimit u))
    (D.evenDerivative_compact u ht.compact) (fun _ => rfl)
    (symmetry_instrument h w a ht.ratio) ?_ (mul_nonneg hB hM) hp hr ?_ hd
  · intro L
    rw [ContinuousLinearMap.comp_apply,hm.derivative_instrument hy hu h hK hs hi ht,
      symmetry_instrument h w a ht.ratio]
  intro L
  rw [mul_assoc]
  exact (hb' L).trans (mul_le_mul_of_nonneg_left (hb L) hB)

end UniqueCFT.Report.Lift
end
