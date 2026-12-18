module

public import StressTensor.Experiment.Displacement
public import StressTensor.Experiment.Cover.Main
public import StressTensor.Lower.Radial.Experiment

/-! A single limit on a centered cube determines the reading of the
actual lattice experiment on arbitrary separated supports. The choice of
nearby lattice point disappears before shrinking the physical width. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Lower.Radial (transport OnSeparated)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    {f : Fin 2 → RealTest} {ρ : RealTest} {A : Tensor}
    {L r β κ : ℝ} {x : Point 2}

theorem Converges.of_moved (h : IsMagneticCFTLimit ν z μ R Δ)
    (hm : Affine.MassBound ν A) (hρ : HasCompactSupport ⇑ρ)
    (hf : IsCompactFamily f) (hr : 0 < r)
    (ht : Converges ν z (fun y => moveTest x r ρ y • A)
      (fun i => transport Δ x r (f i)) L) :
    Converges ν z (fun y => ρ y • A) f L := by
  intro b ω hb hω hu
  have hp := mul_pos hb (Real.rpow_pos_of_pos hr (-ω))
  have hn := tendsto_shift h.1 hm (Cover.transport_compact 3 x hr hρ)
    (fun i => Cover.transport_compact Δ x hr (hf i)) (drift_zero x hr) ht hp hω hu
  have hd := ((Scale.factor_pow_limit h hr 2).comp fine).mul (hn.comp (approach_both hr))
  rw [one_mul] at hd
  refine hd.congr' (eventually_curry_iff.mpr ?_)
  filter_upwards [self_mem_nhdsWithin] with g hg
  filter_upwards [self_mem_nhdsWithin] with a ha
  simp only [Function.comp_apply, shift_transport _ _ _ hr]
  rw [Scale.sweep_dilate ν z _ hf b ω Δ (roundSite a x) hg ha hr]
  simp only [Lower.Radial.transport_apply 3 _ hr, sub_self, Real.rpow_zero, inv_one, one_mul]

namespace Centered

variable (h : Centered ν z β κ) (hw : IsMagneticCFTLimit ν z μ R Δ)
include h hw

theorem patch (hf : IsCompactFamily f) (P : Cover.Patch f) :
    ∃ L, Converges ν z P.test f L := by
  obtain ⟨L,hl,_⟩ := h.limit P.move_inner (P.move_family Δ hf) (P.move_outer Δ) P.A
  exact ⟨L,hl.of_moved hw (h.mass P.A) P.compact hf P.pos⟩

theorem separated : OnSeparated ν z := by
  intro H f hH hf hs
  exact Cover.reading_of_patch hf hH hs (h.patch hw hf)

end Centered
end StressTensor.Experiment
end
