module

public import UniqueCFT.Model.Report.Projection.Estimate
public import UniqueCFT.Model.Uniqueness
public import UniqueCFT.Lattice.Report.Lift.PairFixed
public import UniqueCFT.Lattice.Report.Lift.EncodedInput
public import UniqueCFT.Lattice.Report.Lift.Invariant
public import UniqueCFT.Lattice.Report.Insertion.Observable

/-! Spectrum at a calibrated instrument. The power expansion in the
instrument quotient follows from the actual magnetic insertion rule,
radial transfer and the periodic quadrature estimate. All remaining
kernel decay is a one-step statement on the physical directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D Coupling Lift Projection
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical Topology

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}
    {u : Radial.Space P.menu.A} {Δ : ℝ} {K : Kernel P.menu.A} {good : ℕ → Prop}

def Radial.Step.Layers (D : Radial.Step P n w a) (u : Radial.Space P.menu.A) : Prop :=
  ∀ x : Radial.Space P.menu.A, ∃ V : ℕ → (Site → P.menu.A) → ℝ,
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 ≤ γ ∧ γ < 1 ∧
      (∀ m, Reads (box m) (V m)) ∧ (∀ m y, V m (P.menu.flip ∘ y) = V m y) ∧
      (∀ m y, |V m y| ≤ C*γ^m) ∧
      ∀ l, ‖D.evenDerivative u x - ∑ m ∈ Finset.range l, bracket w a (V m)‖ ≤ C*γ^l

theorem Projection.Chain.split (h : Chain D u μ Δ K) (hu : u ∈ D.inputs)
    (ho : Odd n) (hn : 1 < n)
    (hobs : ∀ v l, observe h.fixed w a ((D.evenDerivative u ^ l) v) =
      observe h.fixed w a ((D.evenFixedPart u ^ l) v))
    (hq : ∀ x, observe h.fixed w a x = 0 →
      Tendsto (fun l : ℕ => (D.evenDerivative u ^ l) x) atTop (𝓝 0))
    (hl : D.Layers u) : Nonempty (Scaling.Split (D.evenDerivative u)) := by
  obtain ⟨_,_,_,hμ,_⟩ := h.fixed.realized
  have hcf := conformal_field_of_scale_limit (ν := ν) hμ h.scale
  obtain ⟨ρ,hρ,Φ,hΦ,hp⟩ := functional h.fixed w a hμ hcf h.transfer.ratio
  refine Φ.split_of_weighted hμ hcf hρ hp hn
    (D.evenDerivative_compact u h.transfer.compact) hq ?_
  intro x
  obtain ⟨V,_,_,_,hγ,hγ',hr,he,hb,ht⟩ := hl x
  exact weighted_layers h hμ hcf hΦ hu ho hn hobs x V hγ hγ' hr he hb ht

namespace Lift.Sound

variable (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Fixed P D.slot μ n D.positive Δ K)
    (stable : step D μ Δ K =ᵐ[μ.toMeasure] K)

def Contracts (h : Sound D μ Δ good) (hf : Fixed P D.slot μ n D.positive Δ K) : Prop :=
  ∃ j : Direction P D.slot → ℝ, ∃ M ρ : ℝ, 0 ≤ M ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    (∀ L : Direction P D.slot, (∑ y, ‖L.vector μ y‖) ≤ M * j L) ∧
    (∀ L : Direction P D.slot,
      j (calibratedDirection D (encoded P μ K w a) hf h.interior L) ≤ ρ * j L)

include hk stable in
theorem spectral (ho : Odd n) (hn : 1 < n) (hb : Buffer P D.slot n)
    (ht : D.Transfer (encoded P μ K w a))
    (hl : D.Layers (encoded P μ K w a)) (hc : h.Contracts hf) :
    Nonempty (Scaling.Split (D.evenDerivative (encoded P μ K w a))) := by
  let q := encoded P μ K w a
  have hchain : Chain D q μ Δ K := ⟨hf,h.scale,stable,hb,ht,
    fun hb' => h.tower hk stable hb'⟩
  obtain ⟨_,_,_,_,hm,_,hy⟩ := h.successor hk stable
  obtain ⟨j,M,ρ,hM,hp,hr,hb',hd⟩ := hc
  exact hchain.split (h.encoded_input hk) ho hn
    (hm.observe_power hy (hm.tendsto_radial w a) hf stable h.scale h.interior ht)
    (hm.observe_decay hy (hm.tendsto_radial w a) hf stable h.scale h.interior ht hM hp hr hb' hd)
    hl

theorem eventually_spectral (P : Protocol ν p) (w : Radial.Weight)
    (hw : w.value^8*(3/4)<1) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ {a : P.menu.A} (D : Radial.Step P n w a)
      {μ : FieldLaw} {Δ : ℝ} {good : ℕ → Prop} (h : Sound D μ Δ good)
      {K : Kernel P.menu.A}, Eligible P D.slot μ K →
        ∀ hf : Fixed P D.slot μ n D.positive Δ K, step D μ Δ K =ᵐ[μ.toMeasure] K →
          h.Contracts hf → Nonempty (Scaling.Split (D.evenDerivative (encoded P μ K w a))) := by
  filter_upwards [eventually_gt_atTop 1,eventual_buffer P,Radial.Step.eventually_transfer w hw,
    Radial.Step.evenDerivative_layers w hw] with n hn hb ht hl
  intro ho a D μ Δ good h K hk hf stable hc
  obtain ⟨B⟩ := D.block_map
  have hu := h.encoded_input hk
  have hu' := (h.encoded_fixed hk stable B).1
  exact h.spectral hk hf stable ho hn (hb D.slot) (ht D hu) (hl D B hu') hc

end Lift.Sound
end UniqueCFT.Report
end
