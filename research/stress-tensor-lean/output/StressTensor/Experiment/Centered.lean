module

public import StressTensor.Experiment.Readout
public import StressTensor.Probe.Coarse.Curry
public import StressTensor.Unit.Ratio.Basic

/-! One scalar weight in the central cube. A limit at each fixed
relative width and comparison of adjacent grids determine a single
reading for every cutoff power and multiplier. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine (X CoarseLimit WindowComparison MassBound)
open StressTensor.Probe.Coarse (Fixed curry_limit change_exponent)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ρ : RealTest}
    {f : Fin 2 → RealTest} {β κ L ω b : ℝ} {A : Tensor}

/-- Data needed only on the unit chart and its exterior. -/
structure Centered (ν : CriticalState) (z : ℝ → NormalizationFactor) (β κ : ℝ) : Prop where
  spatial : 0 < β
  translation : 0 < κ
  mass : ∀ A, MassBound ν A
  compare : ∀ (ρ : RealTest) (A : Tensor) (f : Fin 2 → RealTest),
    (∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8) → IsCompactFamily f →
    (∀ i, ∀ y ∈ tsupport ⇑(f i), 1/2 < ‖y‖) → WindowComparison (X ν z ρ f A) β κ
  fixed : ∀ (ρ : RealTest) (A : Tensor) (f : Fin 2 → RealTest),
    (∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8) → IsCompactFamily f →
    (∀ i, ∀ y ∈ tsupport ⇑(f i), 1/2 < ‖y‖) → ∃ F, Fixed (X ν z ρ f A) (1/2) F

/-- Simultaneous convergence, with the fine-mesh limit taken first. -/
def Converges (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (H : Point 2 → Tensor) (f : Fin 2 → RealTest) (L : ℝ) : Prop :=
  ∀ b ω : ℝ, 0 < b → 0 < ω → ω < 1 → Tendsto (sweep ν z H f b ω) Ward.scales (𝓝 L)

theorem sweep_limit (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8)
    (hl : CoarseLimit (X ν z ρ f A) (1/2) L)
    (hx : WindowComparison (X ν z ρ f A) β κ) (hβ : 0 < β) (hκ : 0 < κ) :
    Converges ν z (fun y => ρ y • A) f L := by
  intro b ω hb hω hu
  have ht := curry_limit hl (by norm_num) hx hβ hκ hω hu hb
  refine (ht.comp Unit.Ratio.invert).congr' (eventually_curry_iff.mpr ?_)
  refine Eventually.of_forall fun h => ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have he := raw_eq_X ν z f A (Contact.coarseSide h a⁻¹) (b * Contact.coarseCutoff ω h)
    (inv_pos.mpr (show 0 < a from ha)) hi
  rw [inv_inv] at he
  exact he.symm

theorem scales_neBot : Ward.scales.NeBot := by
  refine ⟨fun hn => ?_⟩
  have hf : ∀ᶠ _ in Ward.scales, False := by rw [hn]; simp
  obtain ⟨_,hh⟩ := (eventually_curry_iff.mp hf).exists
  exact hh.exists.choose_spec

namespace Centered

variable (h : Centered ν z β κ)
    (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8)
    (hf : IsCompactFamily f) (ho : ∀ i, ∀ y ∈ tsupport ⇑(f i), 1/2 < ‖y‖)

include h hi hf ho

theorem limit (A : Tensor) :
    ∃ L, Converges ν z (fun y => ρ y • A) f L ∧
      ∀ ω : ℝ, 0 < ω → ω < 1 → CoarseLimit (X ν z ρ f A) ω L := by
  obtain ⟨F,hF⟩ := h.fixed ρ A f hi hf ho
  have hx := h.compare ρ A f hi hf ho
  obtain ⟨L,_,hl,_⟩ := hF.exists_limit (by norm_num) (by norm_num) hx h.spatial h.translation
  exact ⟨L, sweep_limit hi hl hx h.spatial h.translation,
    fun _ => change_exponent hl (by norm_num) hx h.spatial h.translation⟩

theorem coarse (ht : A.trace = 0) (hω : 0 < ω) (hu : ω < 1) :
    CoarseLimit (X ν z ρ f A) ω (reading ν z 2 (fun y => ρ y • A) f) := by
  obtain ⟨L,hL,hc⟩ := h.limit hi hf ho A
  have he : Ward.project (fun y => ρ y • A) = (fun y => ρ y • A) := by
    rw [project_weight, ht, zero_div, zero_smul, sub_zero]
  have hn := scales_neBot
  rw [reading, he, (hL 1 (1/2) one_pos (by norm_num) (by norm_num)).limUnder_eq]
  exact hc ω hω hu

end Centered
end StressTensor.Experiment
end
