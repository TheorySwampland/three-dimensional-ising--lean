module

public import StressTensor.Affine.Centered

/-! The all-order deterministic affine probe limit equals the reading
of the centered physical experiment for a traceless polarization.
The width changes along the complete real mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Unit (Regime)
open StressTensor.Experiment (sweep reading raw_eq_X)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ β κ l ω δ τ : ℝ} {m : ℕ}
    {ρ : RealTest} {A : Tensor} {f : Fin m → RealTest}

namespace Uniform

variable (hu : Uniform ν β κ) (h : IsMagneticCFTLimit ν z μ W Δ)
    (hi : ∀ p ∈ tsupport ⇑ρ, ‖p‖ < 1/8) (hf : IsCompactFamily f)
    (ho : ∀ i, ∀ y ∈ tsupport ⇑(f i), 1/2 < ‖y‖)

include hu h hi hf ho

theorem all_orders (A : Tensor) :
    ∃ L : ℝ, ∀ ω : ℝ, 0 < ω → ω < 1 →
      CoarseLimit (X ν z ρ f A) ω L ∧
      ∀ b : ℝ, 0 < b → Tendsto (sweep ν z (fun x => ρ x • A) f b ω)
        Ward.scales (𝓝 L) := by
  obtain ⟨L,hl⟩ := hu.common_limit h ρ A f hi hf ho
  refine ⟨L,fun ω hw hw' => ⟨(hl ω hw hw').1,?_⟩⟩
  intro b hb
  have ht := (hl ω hw hw').2 b hb
  refine (ht.comp Unit.Ratio.invert).congr' (eventually_curry_iff.mpr ?_)
  refine Eventually.of_forall fun r => ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have he := raw_eq_X ν z f A (Contact.coarseSide r a⁻¹) (b * Contact.coarseCutoff ω r)
    (inv_pos.mpr (show 0 < a from ha)) hi
  rw [inv_inv] at he
  exact he.symm

theorem coarse_reading (ht : A.trace = 0) (hw : 0 < ω) (hw' : ω < 1) :
    CoarseLimit (X ν z ρ f A) ω (reading ν z m (fun x => ρ x • A) f) := by
  obtain ⟨L,hL⟩ := hu.all_orders h hi hf ho A
  have he : Ward.project (fun x => ρ x • A) = fun x => ρ x • A := by
    rw [Experiment.project_weight,ht,zero_div,zero_smul,sub_zero]
  have hn := Experiment.scales_neBot
  have hs := (hL (1/2) (by norm_num) (by norm_num)).2 1 one_pos
  rw [reading, he, hs.limUnder_eq]
  exact (hL _ hw hw').1

theorem power_reading (ht : A.trace = 0) (hr : Regime l ω δ τ)
    (hk : τ ≤ (1-l)*κ - 4*l) :
    Tendsto (fun R => Unit.window ν z ρ f R ((profile ν l ω A).value R))
      atTop (𝓝 (reading ν z m (fun x => ρ x • A) f)) := by
  have hx := hu.window h.1 ρ A f hi hf ho
  have hl := hu.coarse_reading h hi hf ho ht hr.cutoff_pos hr.cutoff_lt_one
  exact window_limit hr hx hu.spatial hu.translation hk hl

end Uniform

/-- One power regime for every finite central measurement. -/
theorem exists_reading (h : IsMagneticCFTLimit ν z μ W Δ) (hδ : 0 < δ) :
    ∃ l ω τ : ℝ, Regime l ω δ τ ∧ ω < δ / (2 * (3 + δ)) ∧
      (∀ A, (profile ν l ω A).Size ν l ω) ∧ PowerBounds ν l ω τ ∧
      ∀ (m : ℕ) (ρ : RealTest) (A : Tensor) (f : Fin m → RealTest),
        (∀ p ∈ tsupport ⇑ρ, ‖p‖ < 1/8) → IsCompactFamily f →
        (∀ i, ∀ y ∈ tsupport ⇑(f i), 1/2 < ‖y‖) → A.trace = 0 →
        Tendsto (fun R => Unit.window ν z ρ f R ((profile ν l ω A).value R))
          atTop (𝓝 (reading ν z m (fun x => ρ x • A) f)) := by
  obtain ⟨β,κ,hu⟩ := uniform ν
  obtain ⟨l,ω,τ,hr,hw,ht,hk⟩ := Unit.exists_regime hδ hu.translation hu.spatial
  exact ⟨l,ω,τ,hr,hw,fun A => actual_size ν A hr,hu.power hr ht.le hk.le,
    fun _ _ _ _ hi hf ho ha => hu.power_reading h hi hf ho ha hr hk.le⟩

end StressTensor.Affine
end
